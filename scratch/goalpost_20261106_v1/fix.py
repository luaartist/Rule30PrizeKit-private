import pathlib
p = pathlib.Path("BUILD.lean")
lines = p.read_text(encoding="utf-8").splitlines()
out = []
skip_dup = False
for l in lines:
    if "cases y.testBit k" in l:
        continue  # remove redundant cases
    if "uEmpty_eq_ub" in l and "sorry" in l:
        continue  # remove duplicate sorry version
    if "show Rule30Ether" in l:
        continue  # remove the show line from the sorry version
    out.append(l)
p.write_text("\n".join(out), encoding="utf-8")
print("fixed", len(lines), "->", len(out), "lines")
