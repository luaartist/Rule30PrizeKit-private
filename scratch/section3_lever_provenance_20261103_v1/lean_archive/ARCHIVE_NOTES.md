# lean_archive — what is here, and what honestly cannot be here

## The four earlier probes: NOT recoverable as files

`SeamProbe.lean`, `SeamBandProbe.lean`, `DynCapProbe.lean`, `LeftPermuteProbe.lean` were created,
compiled with `lake env lean`, and then **deleted before any commit**. They are not in git history and
cannot be restored. Writing "archival copies" of them would mean fabricating files and presenting them
as records, which would misrepresent provenance — so this note records exactly what happened instead.

The **byte-exact, committed** record of their content is the module itself. Each probe's theorems were
transplanted into a numbered section, and those sections are the authoritative copy:

| probe (deleted) | content | absorbed into | status |
|---|---|---|---|
| `SeamProbe.lean` | seam identities A–G: centre-true forces left neighbour, false-centre XOR lock, left invertibility, periodic lock on the true-centre sublattice, right-neighbour invisibility, right latch (2 false steps) | `§1r` — theorems 35cn–35ct | committed, in module |
| `SeamBandProbe.lean` | band manufacture: a true run produces `BandAgree`; run-length bounds `W + 25 < t + P` and `W + 25 < t`; `26 < t` | `§1s` — theorems 35cu–35cx | committed, in module |
| `DynCapProbe.lean` | dynamical cap `W ≤ P − 1`; cap-vs-engine incompatibility (exponential width requirement) | `§1t` — theorems 35cy–35da | committed, in module |
| `LeftPermuteProbe.lean` | left-permutivity and the `T`-uniform reduction `e.p.(c ∥ r) ↔ e.p.(col −1)` | `§1u` — theorems 35db–35dd | committed, in module |

## What *is* here

- `left_permute_decimation_probe_superseded.lean` — the working probe for items 1–11, kept because it
  was committed (as `left_permute_decimation_probe.lean`) before being superseded by `§1v`. **It does
  not compile standalone**: it now re-declares what `§1v` defines. That is expected and is the reason
  it lives here rather than in the build directory. It is a process record, not a buildable artifact.
  Retained deliberately, per the no-deletion rule; the authoritative copy is `§1v`.

## The rule for this folder

Nothing here is built, imported by the lakefile, or referenced by any theorem. Everything here is a
record. If a future reader wants the *content*, read the module section named in the table above.

## Deletions that occurred, recorded rather than hidden

Four files were removed during the session (`SeamProbe`, `SeamBandProbe`, `DynCapProbe`,
`LeftPermuteProbe`), plus ad-hoc build logs (`audit_build.*`, `t.*`, `u.*`, `x.*`, `seam_build.*`,
`v.*`) which were regenerable and were not kept. The policy changed partway through the session to
"move, never delete", which is why the later logs (`w.*`, `v1.*`, `v2.*`, `v3.*`) are present in
`../logs/` rather than gone. That policy switch is itself part of the record.
