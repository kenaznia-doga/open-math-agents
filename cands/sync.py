#!/usr/bin/env python3
"""Fast replacement for the per-file cp loops in tools/check.sh: copies new/changed reductions and statements into the formal-conjectures checkout."""
import os, re, shutil, sys
root, fc = sys.argv[1], sys.argv[2]
for src, dst, pre, lib in (("reductions", "OMAReductions", "R_", "OMAReductions"), ("statements", "OMAStatements", "S_", "OMAStatements")):
    sd = os.path.join(root, src)
    if not os.path.isdir(sd): continue
    dd = os.path.join(fc, dst); os.makedirs(dd, exist_ok=True)
    for f in os.listdir(sd):
        if not f.endswith(".lean"): continue
        target = os.path.join(dd, pre + re.sub(r"[^A-Za-z0-9]", "_", f[:-5]) + ".lean")
        s = os.path.join(sd, f)
        if not os.path.exists(target) or os.path.getsize(target) != os.path.getsize(s) or open(target,'rb').read() != open(s,'rb').read():
            shutil.copyfile(s, target)
    lk = os.path.join(fc, "lakefile.toml"); t = open(lk).read()
    if 'name = "%s"' % lib not in t:
        open(lk, "a").write('\n[[lean_lib]]\nname = "%s"\nglobs = ["%s.+"]\n' % (lib, lib))
