"""Read-only comparison of .lean files between the private repo (target workspace)
and the sibling Rule 30 repos. Nothing is copied or modified here.

Usage: python compare_lean.py
Writes: sync_report.json next to this script.
"""
import hashlib, json, os, sys

REPOS = r"C:\Users\walla\source\repos"
TARGET = "Rule30PrizeKit-private"
SOURCES = ["Rule30PrizeKit", "wolfram-rule30-challenge"]
SKIP_DIRS = {".lake", ".git", "build", "lake-packages", "node_modules", "__pycache__"}


def scan(root):
    out = {}
    for dp, dn, fn in os.walk(root):
        dn[:] = [d for d in dn if d not in SKIP_DIRS]
        for f in fn:
            if f.endswith(".lean"):
                full = os.path.join(dp, f)
                rel = os.path.relpath(full, root).replace("\\", "/")
                with open(full, "rb") as fh:
                    data = fh.read()
                out[rel] = {
                    "sha": hashlib.sha256(data).hexdigest(),
                    "bytes": len(data),
                    "mtime": os.path.getmtime(full),
                    "sorry": data.count(b"sorry"),
                }
    return out


def main():
    target = scan(os.path.join(REPOS, TARGET))
    tgt_by_sha = {}
    tgt_by_name = {}
    for rel, m in target.items():
        tgt_by_sha.setdefault(m["sha"], []).append(rel)
        tgt_by_name.setdefault(os.path.basename(rel), []).append(rel)

    report = {"target": TARGET, "target_count": len(target), "sources": {}}
    for s in SOURCES:
        src = scan(os.path.join(REPOS, s))
        entry = {"count": len(src), "identical": [], "missing": [], "different": [],
                 "content_present_elsewhere": []}
        for rel, m in sorted(src.items()):
            if rel in target:
                if target[rel]["sha"] == m["sha"]:
                    entry["identical"].append(rel)
                else:
                    entry["different"].append({
                        "path": rel,
                        "src_bytes": m["bytes"], "tgt_bytes": target[rel]["bytes"],
                        "src_newer": m["mtime"] > target[rel]["mtime"],
                        "src_sorry": m["sorry"], "tgt_sorry": target[rel]["sorry"],
                    })
            elif m["sha"] in tgt_by_sha:
                entry["content_present_elsewhere"].append(
                    {"path": rel, "same_content_as": tgt_by_sha[m["sha"]]})
            else:
                entry["missing"].append({
                    "path": rel, "bytes": m["bytes"], "sorry": m["sorry"],
                    "same_basename_in_target": tgt_by_name.get(os.path.basename(rel), []),
                })
        report["sources"][s] = entry

    here = os.path.dirname(os.path.abspath(__file__))
    with open(os.path.join(here, "sync_report.json"), "w", encoding="utf-8") as fh:
        json.dump(report, fh, indent=1)

    print("target", TARGET, "lean files:", len(target))
    for s, e in report["sources"].items():
        print(f"\n[{s}] total {e['count']}")
        print("  identical path+content :", len(e["identical"]))
        print("  same content, other path:", len(e["content_present_elsewhere"]))
        print("  same path, DIFFERENT    :", len(e["different"]))
        print("  MISSING from target     :", len(e["missing"]))


if __name__ == "__main__":
    sys.exit(main())
