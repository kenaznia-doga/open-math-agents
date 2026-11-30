import json, os, shutil, subprocess, time
os.makedirs("results", exist_ok=True)
idx = json.load(open("cands/index.json"))
env = dict(os.environ)
for n, meta in idx.items():
    fpath = meta["fpath"]
    os.makedirs(os.path.dirname(fpath), exist_ok=True)
    shutil.copyfile(f"cands/{n}.lean", fpath)
    redp = None
    if meta.get("red"):
        os.makedirs("reductions", exist_ok=True)
        redp = f"reductions/{meta['red']}"
        shutil.copyfile(f"cands/red_{n}.lean", redp)
    t0 = time.time()
    try:
        p = subprocess.run(["timeout", "1500", "bash", "tools/check-fast.sh", fpath, f"results/{n}.json"], capture_output=True, text=True, env=env, timeout=1600)
    except Exception as e:
        open(f"results/{n}.json", "w").write(json.dumps({"verdict": "fault", "reason": "runner: " + repr(e)[:200], "log": ""}))
    if not os.path.exists(f"results/{n}.json"):
        open(f"results/{n}.json", "w").write(json.dumps({"verdict": "fault", "reason": "no verdict", "log": ""}))
    print(n, meta["id"], round(time.time() - t0), json.load(open(f"results/{n}.json")).get("verdict"), flush=True)
    os.remove(fpath)
    if redp and os.path.exists(redp):
        os.remove(redp)
