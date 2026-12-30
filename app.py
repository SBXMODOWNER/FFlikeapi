# ============================================================
#   SBX LIKE API — Multi-region Like Service
#   Owner   : @SBXMODOWNER
#   Channel : @SBXMOD_GIFT
# ============================================================

import os
import re
import json
import time
import random
import base64
import binascii
import asyncio
import urllib.parse
from collections import defaultdict

import aiohttp
import requests
import urllib3
from flask import Flask, request, jsonify
from Crypto.Cipher import AES
from Crypto.Util.Padding import pad
from google.protobuf.json_format import MessageToJson

import like_pb2
import like_count_pb2
import uid_generator_pb2

urllib3.disable_warnings(urllib3.exceptions.InsecureRequestWarning)

app = Flask(__name__)

# ------------------------------------------------------------
#   RUNTIME SETTINGS
# ------------------------------------------------------------
GAME_OB       = "OB56"
CLIENT_VER    = "1.132.12"
TRANSPORT_UA  = "Dalvik/2.1.0 (Linux; U; Android 9; ASUS_Z01QD Build/PI)"

SESSION_IV    = b'tru1*eN!tIC.b}j~'
SESSION_KEY   = b'4>!?DMF*4U+:T$.4'

JWT_PROVIDER  = "https://sbx-jwttoken.vercel.app/token"
JWT_FETCH_MAX = 12
BAN_COOLOFF   = 300
RACE_WINDOW   = 20
BATCH_BUDGET  = 60

# ------------------------------------------------------------
#   REGION -> HOSTS & GROUPS
# ------------------------------------------------------------
SERVER_HOSTS = {
    "IND": "https://clientbp.freefireind.in",
    "BD":  "https://clientbp.ppmainecoonghj.com",
    "ID":  "https://clientbp.ppmainecoonghj.com",
    "ME":  "https://clientbp.ppmainecoonghj.com",
    "PK":  "https://clientbp.ppmainecoonghj.com",
    "RU":  "https://clientbp.ppmainecoonghj.com",
    "BR":  "https://client.us.freefiremobile.com",
    "US":  "https://client.us.freefiremobile.com",
    "SAC": "https://client.us.freefiremobile.com",
    "NA":  "https://client.us.freefiremobile.com",
}

REGION_GROUPS = {
    "BD": "BD", "ID": "BD", "ME": "BD", "PK": "BD", "RU": "BD",
    "IND": "IND",
    "BR": "US", "US": "US", "SAC": "US", "NA": "US",
}

ACCOUNT_FILES = {
    "IND": "account_ind.txt",
    "BD":  "account_bd.txt",
    "BR":  "account_br.txt",
}

# ------------------------------------------------------------
#   IN-MEMORY STATE
# ------------------------------------------------------------
jwt_store      = {}      # uid -> (token_payload, ts)
dead_accounts  = {}      # uid -> ts
liked_targets  = defaultdict(set)
JWT_TTL        = 86400

_limit_state = {"used": 0, "cap": 1000}


# ============================================================
#   JWT UTILITIES
# ============================================================
def decode_jwt_slice(tok, field):
    try:
        seg = tok.split(".")
        if len(seg) < 2:
            return None
        raw = seg[1] + "=" * (-len(seg[1]) % 4)
        return json.loads(base64.urlsafe_b64decode(raw).decode("utf-8", "ignore")).get(field)
    except Exception:
        return None


def infer_ob_version(token_rec):
    src = str(token_rec.get("version", ""))
    hit = re.search(r"OB\d+", src)
    if hit:
        return hit.group(0)
    c = decode_jwt_slice(token_rec.get("token", ""), "release_version")
    return str(c) if c else GAME_OB


def pick_game_server(token_rec, fallback="BD"):
    if token_rec.get("server_url"):
        return token_rec["server_url"].rstrip("/")
    lock = (token_rec.get("lock_region") or fallback).upper()
    return SERVER_HOSTS.get(lock, SERVER_HOSTS["BD"])


def same_region_group(a, b):
    ga = REGION_GROUPS.get((a or "").upper())
    gb = REGION_GROUPS.get((b or "").upper())
    if ga is None or gb is None:
        return (a or "").upper() == (b or "").upper()
    return ga == gb


async def request_jwt_from_source(uid, password, region="BD"):
    enc_pw = urllib.parse.quote(str(password))
    url = f"{JWT_PROVIDER}?uid={uid}&password={enc_pw}"

    try:
        timeout = aiohttp.ClientTimeout(total=JWT_FETCH_MAX)
        async with aiohttp.ClientSession(timeout=timeout) as sess:
            async with sess.get(url) as resp:
                if resp.status != 200:
                    print(f"[!] JWT source rejected {uid}: HTTP {resp.status}")
                    return None
                body = await resp.json()
                if not isinstance(body, dict) or not body.get("token"):
                    print(f"[!] JWT source empty {uid}")
                    return None

                tok = body["token"]
                lock = (
                    body.get("lock_region")
                    or body.get("region")
                    or decode_jwt_slice(tok, "lock_region")
                    or decode_jwt_slice(tok, "region")
                    or decode_jwt_slice(tok, "lockRegion")
                    or region
                )
                lock = str(lock).upper()

                ver = (
                    body.get("version")
                    or decode_jwt_slice(tok, "release_version")
                    or decode_jwt_slice(tok, "releaseVersion")
                    or f"{CLIENT_VER} ({GAME_OB})"
                )

                real = body.get("real_uid") or body.get("account_id")
                host = body.get("server_url") or SERVER_HOSTS.get(
                    lock, SERVER_HOSTS.get(region.upper(), SERVER_HOSTS["BD"])
                )

                return {
                    "token": tok,
                    "server_url": host,
                    "lock_region": lock,
                    "version": str(ver),
                    "real_uid": str(real) if real else None,
                }
    except Exception as e:
        print(f"[!] JWT source error {uid}: {e}")
        return None


async def fetch_cached_jwt(uid, password, region="BD"):
    now = time.time()
    if uid in jwt_store:
        rec, ts = jwt_store[uid]
        if now - ts < JWT_TTL:
            return rec

    fresh = await request_jwt_from_source(uid, password, region)
    if fresh:
        jwt_store[uid] = (fresh, now)
        return fresh

    if uid in jwt_store:
        return jwt_store[uid][0]
    return None


# ============================================================
#   ACCOUNT LOADER
# ============================================================
def load_region_accounts(region):
    base = os.path.dirname(os.path.abspath(__file__))

    json_path = os.path.join(base, f"accounts-{region.upper()}.json")
    if os.path.exists(json_path):
        try:
            with open(json_path, "r", encoding="utf-8") as f:
                rows = json.load(f)
            out = []
            for row in rows:
                out.append({
                    "uid": str(row["uid"]),
                    "password": row.get("password", ""),
                    "token": row.get("jwt_token"),
                })
            print(f"[+] Loaded {len(out)} from accounts-{region.upper()}.json")
            return out
        except Exception as e:
            print(f"[!] JSON load failed {region}: {e}")

    fname = ACCOUNT_FILES.get(region.upper())
    if not fname:
        fname = "account_bd.txt"

    path = os.path.join(base, fname)
    if not os.path.exists(path):
        return []

    out = []
    try:
        with open(path, "r", encoding="utf-8", errors="ignore") as f:
            for line in f:
                line = line.strip()
                if not line or line.startswith("#") or ":" not in line:
                    continue
                uid_part, pw_part = line.split(":", 1)
                uid_part, pw_part = uid_part.strip(), pw_part.strip()
                if uid_part and pw_part:
                    out.append({"uid": uid_part, "password": pw_part, "token": None})
    except Exception as e:
        print(f"[!] txt load failed {region}: {e}")

    print(f"[+] Loaded {len(out)} from {fname}")
    return out


# ============================================================
#   TOKEN DISCOVERY (race)
# ============================================================
async def find_active_token(accounts, region, parallel=20, window=RACE_WINDOW):
    now = time.time()
    pool = [
        a for a in accounts
        if a["uid"] not in dead_accounts
        or (now - dead_accounts[a["uid"]] >= BAN_COOLOFF)
    ]
    if not pool:
        return None

    found = {"acc": None, "info": None}
    ready = asyncio.Event()
    sem = asyncio.Semaphore(parallel)

    async def probe(acc):
        async with sem:
            if ready.is_set():
                return
            if acc.get("token"):
                found["acc"] = acc
                found["info"] = {
                    "token": acc["token"],
                    "lock_region": region,
                    "version": f"{CLIENT_VER} ({GAME_OB})",
                    "server_url": None,
                    "real_uid": None,
                }
                ready.set()
                return

            info = await fetch_cached_jwt(acc["uid"], acc["password"], region)
            if info and info.get("token"):
                if not same_region_group(info.get("lock_region"), region):
                    print(f"[!] Skip {acc['uid']} (region {info.get('lock_region')} vs {region})")
                    return
                if found["acc"] is None:
                    found["acc"] = acc
                    found["info"] = info
                    ready.set()
            else:
                dead_accounts[acc["uid"]] = time.time()

    tasks = [asyncio.create_task(probe(a)) for a in pool[:100]]
    try:
        await asyncio.wait_for(ready.wait(), timeout=window)
    except asyncio.TimeoutError:
        pass
    finally:
        for t in tasks:
            if not t.done():
                t.cancel()

    return (found["acc"], found["info"]) if found["acc"] else None


# ============================================================
#   PAYLOAD / ENCRYPTION
# ============================================================
def aes_encrypt_hex(raw_plain):
    cipher = AES.new(SESSION_KEY, AES.MODE_CBC, SESSION_IV)
    return binascii.hexlify(cipher.encrypt(pad(raw_plain, AES.block_size))).decode("utf-8")


def encode_target_uid(uid):
    msg = uid_generator_pb2.uid_generator()
    msg.krishna_ = int(uid)
    msg.teamXdarks = 1
    return aes_encrypt_hex(msg.SerializeToString())


def build_like_request_body(uid, region):
    msg = like_pb2.like()
    msg.uid = int(uid)
    msg.region = region
    return msg.SerializeToString()


# ============================================================
#   PROFILE FETCH (before/after)
# ============================================================
def decode_profile_blob(binary):
    try:
        obj = like_count_pb2.Info()
        obj.ParseFromString(binary)
        return obj
    except Exception as e:
        print(f"[!] profile decode failed: {e}")
        return None


def fetch_player_profile(encrypted_uid, host, token, ob_release):
    url = f"{host.rstrip('/')}/GetPlayerPersonalShow"
    payload = bytes.fromhex(encrypted_uid)
    headers = {
        "User-Agent": TRANSPORT_UA,
        "Authorization": f"Bearer {token}",
        "Content-Type": "application/x-www-form-urlencoded",
        "X-GA": "v1 1",
        "ReleaseVersion": ob_release,
    }
    try:
        r = requests.post(url, data=payload, headers=headers, verify=False, timeout=10)
        print(f"[INFO] HTTP {r.status_code} | {len(r.content)}B | {url}")
        if r.status_code != 200:
            print(f"[INFO] body: {r.text[:200]}")
            return None
        return decode_profile_blob(r.content)
    except Exception as e:
        print(f"[!] profile fetch error: {e}")
        return None


# ============================================================
#   LIKE DISPATCH
# ============================================================
async def post_like_request(encrypted_body, token, like_url, ob_release, acc_uid="?"):
    try:
        body_bytes = bytes.fromhex(encrypted_body)
        headers = {
            "User-Agent": TRANSPORT_UA,
            "Authorization": f"Bearer {token}",
            "Content-Type": "application/x-www-form-urlencoded",
            "X-GA": "v1 1",
            "X-Unova": "1",
            "ReleaseVersion": ob_release,
        }
        async with aiohttp.ClientSession() as sess:
            async with sess.post(like_url, data=body_bytes, headers=headers, timeout=5, ssl=False) as resp:
                if resp.status != 200:
                    text = await resp.text()
                    print(f"[LIKE-FAIL] acc={acc_uid} HTTP {resp.status} | {text[:100]!r}")
                return resp.status
    except Exception as e:
        print(f"[LIKE-ERR] acc={acc_uid}: {e}")
        return 500


async def handle_single_like(target_uid, encrypted_body, account, like_url, sem, region, ob_release):
    async with sem:
        now = time.time()
        if account["uid"] in dead_accounts and (now - dead_accounts[account["uid"]] < BAN_COOLOFF):
            return 499, account["uid"]

        if account.get("token"):
            tok_rec = {
                "token": account["token"],
                "lock_region": region,
                "version": f"{CLIENT_VER} ({GAME_OB})",
                "server_url": None,
                "real_uid": None,
            }
        else:
            tok_rec = await fetch_cached_jwt(account["uid"], account["password"], region)

        if not tok_rec:
            dead_accounts[account["uid"]] = time.time()
            return 500, account["uid"]

        if not same_region_group(tok_rec.get("lock_region"), region):
            return 498, account["uid"]

        status = await post_like_request(
            encrypted_body, tok_rec["token"], like_url, ob_release, acc_uid=account["uid"]
        )
        if status == 200:
            liked_targets[target_uid].add(account["uid"])
        return status, account["uid"]


async def dispatch_like_batch(target_uid, region, like_url, ob_release, budget=BATCH_BUDGET):
    body = build_like_request_body(target_uid, region)
    encrypted = aes_encrypt_hex(body)

    accounts = load_region_accounts(region)
    if not accounts:
        return {"success": 0, "failed": 0, "skipped": 0, "total": 0, "already_liked": 0}

    already = liked_targets.get(target_uid, set())
    now = time.time()
    fresh = [
        a for a in accounts
        if a["uid"] not in already
        and (a["uid"] not in dead_accounts or now - dead_accounts[a["uid"]] >= BAN_COOLOFF)
    ]

    print(f"[+] Batch: total={len(accounts)} fresh={len(fresh)} already={len(already)}")
    if not fresh:
        return {"success": 0, "failed": 0, "skipped": 0,
                "total": len(accounts), "already_liked": len(already), "fresh_used": 0}

    cached_first = [a for a in fresh if a["uid"] in jwt_store]
    others = [a for a in fresh if a["uid"] not in jwt_store]
    random.shuffle(others)
    fresh = cached_first + others

    sem = asyncio.Semaphore(25)
    work = [
        asyncio.create_task(handle_single_like(target_uid, encrypted, a, like_url, sem, region, ob_release))
        for a in fresh[:2000]
    ]

    results = []
    deadline = time.time() + budget
    try:
        while work:
            left = deadline - time.time()
            if left <= 0:
                print(f"[!] Batch timeout — dropping {len(work)}")
                break
            done, pending = await asyncio.wait(work, timeout=left, return_when=asyncio.FIRST_COMPLETED)
            work = list(pending)
            for t in done:
                if not t.cancelled():
                    try:
                        r = t.result()
                        if isinstance(r, tuple):
                            results.append(r)
                    except Exception:
                        pass
    finally:
        for t in work:
            if not t.done():
                t.cancel()

    stats = defaultdict(int)
    ok = fail = skip = mismatch = 0
    for status, _ in results:
        stats[status] += 1
        if status == 200: ok += 1
        elif status == 499: skip += 1
        elif status == 498: mismatch += 1
        else: fail += 1

    print(f"[+] Done: ok={ok} fail={fail} skip={skip} mismatch={mismatch}")
    return {
        "success": ok,
        "failed": fail,
        "skipped": skip,
        "region_mismatch": mismatch,
        "status_counts": dict(stats),
        "total": len(accounts),
        "already_liked": len(already),
        "fresh_used": len(results),
    }


# ============================================================
#   ROUTES
# ============================================================
@app.route("/like", methods=["GET"])
def route_like():
    target_uid = request.args.get("uid")
    region = request.args.get("server_name", "").upper()

    if not target_uid or not region:
        return jsonify({"error": "uid and server_name are required"}), 400

    if region not in SERVER_HOSTS:
        return jsonify({"error": f"Unknown server_name '{region}'",
                        "supported": sorted(SERVER_HOSTS.keys())}), 400

    accounts = load_region_accounts(region)
    if not accounts:
        return jsonify({"error": f"No accounts available for {region}"}), 500

    encrypted_uid = encode_target_uid(target_uid)

    raced = asyncio.run(find_active_token(accounts, region))
    if not raced:
        return jsonify({
            "error": "No healthy account found for this region",
            "dead_count": len(dead_accounts),
            "hint": "Verify account file / JWT provider",
            "status": 0,
        }), 200

    acc, tok_rec = raced
    print(f"[+] Active: acc={acc['uid']} region={tok_rec.get('lock_region')} ver={tok_rec.get('version')}")

    host = pick_game_server(tok_rec, region)
    ob_release = infer_ob_version(tok_rec)
    print(f"[+] host={host} ob={ob_release}")

    before = fetch_player_profile(encrypted_uid, host, tok_rec["token"], ob_release)
    if before is None:
        return jsonify({"error": "Could not read target profile", "status": 0}), 200

    try:
        before_json = json.loads(MessageToJson(before))
        before_likes = int(before_json["AccountInfo"].get("Likes", 0))
    except Exception as e:
        print(f"[!] before parse: {e}")
        return jsonify({"error": "Profile parse failed", "status": 0}), 200

    like_url = f"{host.rstrip('/')}/LikeProfile"
    asyncio.run(dispatch_like_batch(target_uid, region, like_url, ob_release))

    after = fetch_player_profile(encrypted_uid, host, tok_rec["token"], ob_release)
    if after is None:
        return jsonify({"error": "Could not verify after", "status": 0}), 200

    try:
        after_json = json.loads(MessageToJson(after))
        after_likes = int(after_json["AccountInfo"].get("Likes", 0))
        pid = int(after_json["AccountInfo"]["UID"])
        pname = str(after_json["AccountInfo"]["PlayerNickname"])
        given = after_likes - before_likes

        _limit_state["used"] += 1 if given > 0 else 0

        return jsonify({
            "LikesGivenByAPI": given,
            "LikesafterCommand": after_likes,
            "LikesbeforeCommand": before_likes,
            "PlayerNickname": pname,
            "UID": pid,
            "status": 1 if given != 0 else 2,
        })
    except Exception as e:
        return jsonify({"error": str(e), "status": 0}), 500


@app.route("/gen-tokens", methods=["GET"])
def route_gen_tokens():
    if request.args.get("key") != "ABHI":
        return jsonify({"error": "bad key"}), 403

    region = request.args.get("server", "IND").upper()
    parallel = int(request.args.get("parallel", 20))
    save = request.args.get("save", "0") == "1"
    force = request.args.get("force", "0") == "1"

    accounts = load_region_accounts(region)
    if not accounts:
        return jsonify({"error": "no accounts"}), 404

    base = os.path.dirname(os.path.abspath(__file__))
    out_path = os.path.join(base, f"accounts-{region}.json")

    cache = {}
    if not force and os.path.exists(out_path):
        try:
            with open(out_path, "r", encoding="utf-8") as f:
                for r in json.load(f):
                    if r.get("jwt_token"):
                        cache[str(r["uid"])] = r["jwt_token"]
        except Exception:
            pass

    print(f"[*] gen-tokens region={region} n={len(accounts)} parallel={parallel}")

    async def worker_pool():
        sem = asyncio.Semaphore(parallel)
        done_cnt = {"n": 0, "t0": time.time()}
        lock = asyncio.Lock()

        async def one(acc):
            async with sem:
                if not force and acc["uid"] in cache:
                    async with lock:
                        done_cnt["n"] += 1
                    return {
                        "uid": acc["uid"], "password": acc["password"],
                        "jwt_token": cache[acc["uid"]],
                        "lock_region": None, "version": None,
                        "status": "cached",
                    }

                info = await request_jwt_from_source(acc["uid"], acc["password"], region)
                async with lock:
                    done_cnt["n"] += 1
                    if done_cnt["n"] % 25 == 0:
                        print(f"[PROG] {done_cnt['n']}/{len(accounts)} in {round(time.time() - done_cnt['t0'], 1)}s")

                if info:
                    return {
                        "uid": acc["uid"], "password": acc["password"],
                        "jwt_token": info["token"],
                        "lock_region": info.get("lock_region"),
                        "version": info.get("version"),
                        "status": "ok",
                    }
                return {
                    "uid": acc["uid"], "password": acc["password"],
                    "jwt_token": None, "lock_region": None, "version": None,
                    "status": "fail",
                }

        return await asyncio.gather(*[one(a) for a in accounts])

    t0 = time.time()
    rows = asyncio.run(worker_pool())
    dur = round(time.time() - t0, 2)

    ok = [r for r in rows if r["status"] == "ok"]
    cached = [r for r in rows if r["status"] == "cached"]
    fail = [r for r in rows if r["status"] == "fail"]

    saved_n = 0
    saved_flag = False
    if save:
        payload = [
            {"uid": r["uid"], "password": r["password"], "jwt_token": r["jwt_token"]}
            for r in rows if r["jwt_token"]
        ]
        try:
            with open(out_path, "w", encoding="utf-8") as f:
                json.dump(payload, f, indent=2)
            saved_flag = True
            saved_n = len(payload)
        except Exception as e:
            print(f"[!] save failed: {e}")

    print(f"[*] Finished: new={len(ok)} cached={len(cached)} fail={len(fail)} time={dur}s")
    return jsonify({
        "total": len(rows),
        "success_new": len(ok),
        "already_had": len(cached),
        "failed": len(fail),
        "time": f"{dur}s",
        "saved_to_file": saved_flag,
        "saved_count": saved_n,
        "accounts": rows,
    })


@app.route("/reset-cache", methods=["GET"])
def route_reset_cache():
    if request.args.get("key") != "ABHI":
        return jsonify({"error": "bad key"}), 403
    liked_targets.clear()
    jwt_store.clear()
    dead_accounts.clear()
    return jsonify({"message": "cleared"})


@app.route("/", methods=["GET"])
def route_root():
    return jsonify({
        "service": "like-api",
        "ob": GAME_OB,
        "client": CLIENT_VER,
        "dead_cached": len(dead_accounts),
    })


if __name__ == "__main__":
    print(f"boot | ob={GAME_OB} | client={CLIENT_VER}")
    print(f"jwt provider: {JWT_PROVIDER}")
    app.run(host="0.0.0.0", port=5001, debug=True, use_reloader=False)