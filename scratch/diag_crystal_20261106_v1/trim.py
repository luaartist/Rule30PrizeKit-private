import pathlib
p = pathlib.Path("deep_crystal.py")
lines = p.read_text(encoding="utf-8").splitlines()
cut = 0
for i, l in enumerate(lines):
    if l.startswith("if __name__"):
        cut = i
        break
keep = lines[:89] if cut == 0 else lines[:cut]
keep.append("if __name__ == \"__main__\":")
keep.append("    main()")
p.write_text("\n".join(keep) + "\n", encoding="utf-8")
print("file now", len(keep), "lines")
