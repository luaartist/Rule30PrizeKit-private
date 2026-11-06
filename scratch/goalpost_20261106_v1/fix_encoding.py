import pathlib
p = pathlib.Path("BUILD.lean")
raw = p.read_bytes()
# The file has UTF-8 bytes for ∀∃∧→ but they were written through a pipeline
# that re-encoded them. Fix by replacing the mojibake sequences.
fixes = [
    (b"\xc3\xa2\xc2\x88\xc2\x80", "\u2200".encode("utf-8")),  # â...
    (b"\xc3\xa2\xc2\x88\xc2\x83", "\u2203".encode("utf-8")),  # â...
    (b"\xc3\xa2\xc2\x88\xc2\xa7", "\u2227".encode("utf-8")),  # â...
    (b"\xc3\xa2\xc2\x86\xc2\x92", "\u2192".encode("utf-8")),  # â...
]
for old, new in fixes:
    raw = raw.replace(old, new)
p.write_bytes(raw)
print("fixed", sum(1 for _ in fixes), "replacements")
