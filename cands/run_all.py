import json, os, re, shutil, subprocess, time
os.makedirs("results", exist_ok=True)
idx = json.load(open("cands/index.json"))
env = dict(os.environ)
ROOT = os.getcwd(); FC = env["OMA_FC"]
synced = False
for n, meta in idx.items():
    t0 = time.time()
    if meta.get("explore"):
        if not synced:
            subprocess.run(["python3", "cands/sync.py", ROOT, FC]); synced = True
        src = open(f"cands/{n}.lean").read()
        m = re.search(r"^import\s+(\S+)", src, re.M); mod = m.group(1) if m else "Mathlib"
        log = ""
        if mod != "Mathlib":
            p = subprocess.run(["timeout", "1200", "lake", "build", mod], cwd=FC, capture_output=True, text=True)
            if p.returncode: log += "BUILD FAILED\n" + (p.stdout + p.stderr)[-4000:]
        fn = os.path.join(FC, f"Explore_{n}.lean"); open(fn, "w").write(src)
        p = subprocess.run(["timeout", "1500", "lake", "env", "lean", fn], cwd=FC, capture_output=True, text=True)
        log += (p.stdout + p.stderr)
        open(f"results/{n}.json", "w").write(json.dumps({"verdict": "explore", "rc": p.returncode, "reason": "", "log": log[-60000:]}))
        os.remove(fn)
    else:
        fpath = meta["fpath"]
        os.makedirs(os.path.dirname(fpath), exist_ok=True)
        shutil.copyfile(f"cands/{n}.lean", fpath)
        try:
            subprocess.run(["timeout", "1500", "bash", "tools/check-fast.sh", fpath, f"results/{n}.json"], capture_output=True, text=True, env=env, timeout=1600)
        except Exception as e:
            open(f"results/{n}.json", "w").write(json.dumps({"verdict": "fault", "reason": "runner: " + repr(e)[:200], "log": ""}))
        if not os.path.exists(f"results/{n}.json"):
            open(f"results/{n}.json", "w").write(json.dumps({"verdict": "fault", "reason": "no verdict", "log": ""}))
        os.remove(fpath)
    print(n, meta["id"], round(time.time() - t0), json.load(open(f"results/{n}.json")).get("verdict"), flush=True)
