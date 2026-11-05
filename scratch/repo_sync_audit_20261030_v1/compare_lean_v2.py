"""Layout-aware, read-only comparison. Classifies every source .lean file against the
target repo by content hash, then by basename. Nothing is copied here.
Writes sync_report_v2.json.
"""
import hashlib, json, os, sys

REPOS = r"C:\Users\walla\source\repos"
TARGET = "Rule30PrizeKit-private"
SOURCES = ["Rule30PrizeKit", "wolfram-rule30-challenge"]
SKIP = {".lake", ".git", "build", "lake-packages", "node_modules", "__pycache__"}


def scan(root):
    out = {}
    for dp, dn, fn in os.walk(root):
        dn[:] = [d for d in dn if d not in SKIP]
        for f in fn:
            if f.endswith(".lean"):
                full = os.path.join(dp, f)
                rel = os.path.relpath(full, root).replace("\\", "/")
                data = open(full, "rb").read().replace(b"\r\n", b"\n")
                out[rel] = dict(sha=hashlib.sha256(data).hexdigest(), bytes=len(data),
                                sorry=data.count(b"sorry"), mtime=os.path.getmtime(full))
    return out


def main():
    tgt = scan(os.path.join(REPOS, TARGET))
    by_sha, by_base = {}, {}
    for rel, m in tgt.items():
        by_sha.setdefault(m["sha"], []).append(rel)
        by_base.setdefault(os.path.basename(rel), []).append(rel)
    rep = {}
    for s in SOURCES:
        src = scan(os.path.join(REPOS, s))
        c = dict(count=len(src), content_in_target=0, new=[], same_name_different=[])
        for rel, m in sorted(src.items()):
            if m["sha"] in by_sha:
                c["content_in_target"] += 1
                continue
            base = os.path.basename(rel)
            cands = by_base.get(base, [])
            if not cands:
                c["new"].append(dict(path=rel, bytes=m["bytes"], sorry=m["sorry"]))
            else:
                best = max(cands, key=lambda p: tgt[p]["bytes"])
                c["same_name_different"].append(dict(
                    path=rel, src_bytes=m["bytes"], src_sorry=m["sorry"],
                    src_newer=m["mtime"] > tgt[best]["mtime"],
                    target_candidates=[dict(path=p, bytes=tgt[p]["bytes"], sorry=tgt[p]["sorry"])
                                       for p in cands[:4]]))
        rep[s] = c
    json.dump(rep, open(os.path.join(os.path.dirname(os.path.abspath(__file__)),
                                      "sync_report_v2.json"), "w"), indent=1)
    for s, c in rep.items():
        print(f"[{s}] total={c['count']} content_already_in_target={c['content_in_target']} "
              f"truly_new_name={len(c['new'])} same_name_different_content={len(c['same_name_different'])}")
        for n in c["new"]:
            print("   NEW", n["path"], n["bytes"], "sorry=", n["sorry"])
        for d in c["same_name_different"][:40]:
            t = d["target_candidates"][0]
            print("   DIFF", d["path"], f"src={d['src_bytes']}B/sorry{d['src_sorry']}",
                  f"tgt={t['bytes']}B/sorry{t['sorry']} ({t['path']})", "src_newer" if d["src_newer"] else "")


main()
