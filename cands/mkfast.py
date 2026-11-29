import re
s = open("tools/check.sh").read()
a = s.index("# Merged reductions become")
b = s.index('TYPE="$(field type)"')
open("tools/check-fast.sh", "w").write(s[:a] + 'python3 "$ROOT/cands/sync.py" "$ROOT" "$FC"\n' + s[b:])
