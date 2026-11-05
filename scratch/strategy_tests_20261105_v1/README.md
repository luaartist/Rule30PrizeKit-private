# strategy_tests_20261105_v1 — canonical home for `StrategyTests.lean`

This folder is the **canonical source location** for `StrategyTests.lean`. The notes repository
`luaartist/Wolfram-30-Notes` is notes-only and records this file's path, commit and hash rather than
carrying a copy.

| field | value |
|---|---|
| file | `Rule30PrizeKit-private/scratch/strategy_tests_20261105_v1/StrategyTests.lean` |
| bytes | 13821 |
| sha256 | `846598DA1A98CE8773D4A498E49B709608B258725BDDB9806B2DDFBE03388601` |
| authored | 2026-11-05, by a separate agent, originally placed in the notes repository |
| moved here | 2026-11-05, to satisfy the notes-only policy |
| `Rule30PrizeKit-private` revision | `9e2ecb79931f4fa4e319fc3c39af225b874a1e72` (branch `seam-exploration`) |
| Lean | `leanprover/lean4:v4.35.0` |

The hash was verified identical on both copies at move time, so the bytes are the same file.

## What it is

30 top-level declarations in namespace `StrategyTests`, organised as the other agent described in
`Wolfram-30-Notes/notes/strategy-comparison.md`:

| part | content |
|---|---|
| A | reproduction of the core of `Local010Forcing.lean` from its printed source |
| B | a single black row-1 cell already forces a black row-0 cell |
| C | for general drivers, neither unbounded black row-1 cells nor infinite row-0 support gives unbounded `010` (driver `a3` refutes both converses) |
| D | support transfer to `Psi empty` is definitional for the driver `aPsi` |
| E | transfer for the gate driver `boundary emptyGate` (293-step shift + light cone) |
| F | the row-1-white dichotomy step |
| G | `CQ01Empty ↔ UnboundedRow1Black aPsi ∨ EventuallyAllBlack aPsi` (the only `Classical.choice` use) |

## Dependency: it does not currently build in this tree

`StrategyTests.lean` imports

```lean
import Ruliology.CellularAutomata.Rule30GateTrap
```

`Rule30GateTrap.lean` is **not present** in either local research tree:

- `Rule30PrizeKit-private/lean/` — absent;
- `Rule30PrizeKit` working tree at `00900564` — absent.

It exists in `Rule30PrizeKit` **`upstream/main`**, added by commit
`2d7e9c4` ("Rule30GateTrap: a closed trap for the gate of the alternating-driven right half, and
CQ01Empty from Q01Gap (#64)"). The same ref also carries
`Rule30SpacingRenormalization.lean`, `Rule30SpacingGapCounterexample.lean` and `Rule30ExactReturn.lean`.

So the file is preserved but **not reproducible in place** until `Rule30GateTrap` is available in the
import path. The other agent ran it against kit `c42f6e5` on Linux, where that module was present.

## Build command, once the dependency is available

```powershell
# from a tree that has Rule30GateTrap in lean/Ruliology/CellularAutomata/
cd Rule30PrizeKit-private/scratch/placeholder_theoretical_branches_20261101_v1
lake env lean ..\strategy_tests_20261105_v1\StrategyTests.lean
```

Or, in a checkout that already contains it:

```sh
lake build Ruliology.CellularAutomata.Rule30GateTrap
lake env lean path/to/StrategyTests.lean
```

## Recorded verification output

Captured, **not** reproduced here — it belongs to the other agent's run against kit `c42f6e5` on
Linux:

- `Wolfram-30-Notes/notes/strategy-tests/axioms_output.txt` — 13 axiom lines;
- `Wolfram-30-Notes/notes/strategy-tests/run_200000.txt` — T1/T2/T3 computation output.

Reported result for that run: exit 0, 0 errors, no `sorry` in the file, no `sorryAx` in any axiom
list. **This has not been independently re-run against the tree recorded above.** It is a supplied
result.

## Why the file moved

`luaartist/Wolfram-30-Notes` is notes-only: no `.lean` files, no copied proof source. Executable
proof source lives in the research repository. The notes repository keeps a provenance stub at
`notes/strategy-tests/README.md` pointing here.