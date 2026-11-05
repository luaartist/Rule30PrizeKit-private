# Markov framing: what it dissolves, and the correction to my own first draft

Tested in `markov_test.py`. Three readings: one refuted by theorem, one measured, one reframed.
This is §17 of `REPORT.md`, split out because the append anchor went stale.

## 17.1 Finite-state / memorylessness — REFUTED, by a result already in hand

The attractive Markov version is: find a bounded-width frontier state `S_k` with

```
S_{k+1} = T(S_k, v_k)          F 0 k = g(S_k)
```

**No such state can exist.** The footprint theorem (§16), verified over all `2^12` assignments, shows
`F 0 k` depends on exactly `v 0 .. v (floor(k/2))` — *every* bit of the prefix, no more and no fewer.
A memoryless update would make the dependence a bounded window. Under minimality there is no
finite-state representation with respect to `v`. The breaker is not a missing transition matrix; it is
the absence of one, and the footprint is the proof.

## 17.2 Correction to my own draft — before anyone cites it

My first draft said: *"if a finite state exists, pigeonhole gives eventual periodicity."* **Wrong**,
and wrong for exactly the reason the exercise exists: `v` is an **input**, not a fixed transition
kernel. With a varying input the system is a **transducer**, and `S_{k+1} = T(S_k, v_k)` is
time-inhomogeneous. No pigeonhole, no eventual periodicity, no stationarity. A Markov *chain* needs
fixed transitions; what we have is a **driven automaton**, and driven automata are not Markov chains.

Only two things restore a Markov chain:

- a **periodic** driver `v` — then `T(·, v_k)` cycles and pigeonhole genuinely applies; but `v`'s
  periodicity is unknown and the gap law does not imply it (gaps 3 or 5 in arbitrary order);
- replacing deterministic `v` by a **stationary random source** — gives a stationary process but proves
  nothing about the actual sequence.

## 17.3 Stationary / mixing reading — measured, and this is the useful part

Under uniform random `v` the odd depths are exactly balanced (2048/4096), so the natural prediction is
`P(010) = 1/8`. Measured over 600 depths:

| trial | `010` count | density | windowed (per 100 depths) |
|---|---|---|---|
| 0 | 77 / 597 | 0.1290 | 0.08 0.11 0.15 0.12 0.17 |
| 1 | 74 / 597 | 0.1240 | 0.09 0.12 0.13 0.13 0.17 |
| 2 | 97 / 597 | 0.1625 | 0.14 0.14 0.17 0.25 0.12 |

Parity of `010` sites is not locked: 37 even offset, 27 odd.

Density sits at `≈ 1/8` and does not drift toward zero. A **heuristic**, not a proof — but it
identifies the proof *shape*: the target needs a **positivity / equidistribution** argument, not a
periodicity one.

## 17.4 The Markov object that actually exists: the {3,5} gap SFT

The genuinely Markovian structure is on the **input**. The upstream gap law says: after 146, every
black of `v` is followed by the next black at distance 3 or 5. So `v` is determined by a gap sequence
over `{3, 5}` — a **two-state subshift of finite type**, the path space of a 2-state graph with edges
labelled 3 and 5.

The breaker then reads exactly:

> **is the output column `F 0` a sofic image of the 2-state {3,5} SFT, with finite memory?**

§17.1 answers it: **no finite memory in `v`**, so not sofic-with-bounded-memory.

## 17.5 Net

| reading | verdict |
|---|---|
| finite-state / memoryless over `v` | **refuted by the footprint theorem** |
| pigeonhole / eventual periodicity | **invalid** — driven transducer, not a chain (my own draft error) |
| stationary / mixing | **measured**: density `≈1/8`, stable; proof shape is positivity, not periodicity |
| {3,5} gap SFT on `v` | **real**, but the output is not a finite-memory sofic image of it |

Check that the SFT constraint does not kill the target: synthetic gap-legal `v` (random gaps in
`{3,5}`) gives `010` densities 0.1122, 0.1139, 0.1340 — still `≈1/8`.

**Caveat:** that `v` is synthetic. It tests the constraint class, not the real `u empty`.

## 17.6 Verdict

Markov does **not** dissolve the breaker. It does something more useful: it names the exact reason the
breaker resists — a driven transducer with unbounded memory over a non-periodic input, so neither
memorylessness nor ergodicity applies — and it converts the target from a periodicity question into a
**density** question. If the density reading is right, the eventual proof is a positive-density
argument on the `{3,5}` gap language, and the finite-state family is provably not where the answer
lives.
