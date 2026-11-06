import re
from pathlib import Path

p = Path("BUILD.lean")
s = p.read_text(encoding="utf-8")

# 1. extract the drv_eq_testBit block
lines = s.split("\n")
start = next(i for i, l in enumerate(lines) if "drv_eq_testBit" in l and "theorem" in l)
# find the end: the next line that starts with "def " or is blank after the last | pattern
end = start + 1
while end < len(lines) and (lines[end].startswith("  |") or lines[end].strip() == "" or "show" in lines[end] or "rw" in lines[end] or "exact" in lines[end] or "omega" in lines[end]):
    end += 1
block = lines[start:end]
del lines[start:end]

# 2. find where to insert: after "uEmpty_eq_ub"
ins = next(i for i, l in enumerate(lines) if "uEmpty_eq_ub" in l)
lines[ins:ins] = [""] + block + [""]

p.write_text("\n".join(lines), encoding="utf-8")
print("moved drv_eq_testBit after uEmpty_eq_ub")
print("file is now", len(lines), "lines")
