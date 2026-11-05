# Compensated pairs — structure, or passing through?

Probe: `probe_compensation_lifetime.ps1` → `compensation_lifetime_results.csv`, `cmp_out.txt`.

## The question

At the last `2 → 1` split of width `j*`, theorem **35ck** pins the local geometry under `hcenter`: the centre is false at `t+j*` and `u+j*`, both neighbours differ, and because `L` and `R` **both** flip the `xor` is preserved — the split is *compensated*.

The pool dies at `j*`, but the two **times** `t` and `u` are just numbers: they keep evolving. So the question is well posed — does the compensated pattern outlive the event?

- **structure** → a trackable object, something to build a law on;
- **passing through** → an artefact of the width at which the pool happened to die.

## Protocol

Calibrated on `cell(14,−3)=True`. Locate `j*` and the pair `[t,u]`. Then for `d = j* … j*+20`, test the pattern

```
compensated(d)  :=  cell(t+d,0) = cell(u+d,0)  ∧  cell(t+d,−1) ≠ cell(u+d,−1)  ∧  cell(t+d,+1) ≠ cell(u+d,+1)
```

and report the unbroken run starting at `d = j*`.

## A wrong assumption, caught by the probe

My first version asserted "position 0 must be `Y`, because 35ck proves it" and **aborted on the first configuration**. That abort was correct: **35ck is stated under `hcenter`**, which the real orbit does not satisfy. A theorem about a hypothetical periodic centre cannot calibrate a probe on the real automaton. The assert was removed and the finding kept as `EC-HCENTER-SHADOW`.

*Then* the indexing bug (`t + d` instead of `t + j* + d`) was found by the same assert before removal — the two errors overlapped, and only careful separation showed which was which.

## Results

```
d = j* .. j*+20        'Y' = compensated at that d
cfg                j*   pair         run  pattern
t0=54 P= 3 K= 4     1  [57,60]        0  ..............Y......
t0=54 P= 3 K= 8     2  [60,75]        0  ..Y............YY....
t0=54 P= 3 K=16     7  [63,90]        0  .......Y.............
t0=54 P= 4 K= 4     2  [54,66]        0  ...YY............Y..Y
t0=54 P= 4 K= 8     4  [66,74]        0  .....Y......Y........
t0=54 P= 5 K= 4     6  [59,69]        0  ............Y..Y...Y.
t0=54 P= 5 K= 8     6  [59,69]        0  ............Y..Y...Y.
t0=54 P= 6 K= 8     4  [66,96]        0  ...Y........Y........
t0=54 P= 7 K= 8     7  [75,89]        0  .Y..................Y
t0=54 P= 8 K= 8     5  [86,110]       0  .......Y.............
t0=54 P=10 K= 8     4  [74,104]       0  ....Y.........YY.....
t0=54 P=12 K= 8     3  [66,102]       1  Y..Y.............Y..Y
t0=60 P= 3 K= 8     2  [60,75]        0  ..Y............YY....
t0=75 P= 5 K= 8     4  [85,95]        0  ............Y........
```

| measure | value |
|---|---|
| compensated at `d = j*` (position 0) | **1 / 14** — only `(54, 12, 8)` |
| maximum unbroken compensated run | **1**, and only in that same configuration |
| configurations with run ≥ 2 | **0 / 14** |
| `Y` frequency over all 294 positions | **33 / 294 = 11.2 %** |
| frequency expected if `Y` were independent chance (`½ · ½ · ½`) | **12.5 %** |

## Verdict: passing through — and mostly absent

Three separate things, all pointing the same way:

1. **It does not persist.** Maximum unbroken run is 1, in one configuration out of fourteen. No compensated pair survives its own event.
2. **It is not even reliably present at the split.** Position 0 is `Y` in `1/14`. The compensated geometry that 35ck guarantees is a consequence of `hcenter`, so on the real orbit it simply need not hold.
3. **It occurs at the chance rate.** `11.2 %` observed against `12.5 %` expected under independence. So the `Y`s scattered through the patterns are coincidences, not recurrences.

So the compensated pair is **not a structure**. It has no lifetime, no invariant, and no persistence to build a law on. Whatever 35ck contributes, it contributes *inside the contradiction*: it says that **if** the centre were `P`-periodic, the final split would have to be compensated — a constraint on the hypothesis, not a feature of the automaton. The data cannot see it, because the hypothesis is false.

## `EC-HCENTER-SHADOW` — new connector, logical class

Not a tooling bug and not a baseline error, but a **category error**: testing an object whose *definition* is conditional on `hcenter` using an unconditional probe. Symptoms: the theorem appears to fail on the real orbit (position 0 is `.` in 13/14), and the temptation is to conclude the theorem is wrong or the probe is broken. Neither is true — the object does not exist there to be tested.

**Kill criterion:** before probing any structure extracted from an `hcenter`-conditional theorem, say what the object *is* on the real orbit. If the answer is "nothing", the probe measures the absence of the hypothesis, not the structure.
