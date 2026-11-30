import re
s = open("tools/check.sh").read()
if "# Merged reductions become" in s:
    a = s.index("# Merged reductions become")
    b = s.index('TYPE="$(field type)"')
    s = s[:a] + 'python3 "$ROOT/cands/sync.py" "$ROOT" "$FC"\n' + s[b:]
# else: upstream check.sh (04:04Z rewrite) already stages merged modules in one pass via prepare_library
open("tools/check-fast.sh", "w").write(s)
