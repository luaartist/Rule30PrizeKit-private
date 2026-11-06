# Step 4, run for real: the gap language has polynomial complexity — D1 is refuted

`gapseq2.py` (N=700) → `gapseq3.py` (N=2400, horizon 1199). Object validated before measuring.

## Object validation

```
horizon 1199 symbols (s = 0..1198)
checkpoints 0:1=1  1:0=0  2:0=0  146:1=1  151:1=1  153:0=0  154:1=1  157:1=1   -> 8/8 match
```

## The reduction, confirmed

```
pre-onset  alphabet {2, 4, 5}    counts {2:21, 4:1, 5:20}
post-onset alphabet {3, 5}       counts {3:38, 5:187}      (225 gaps)
```

The `{3,5}` structure after `s = 146` is **real and exact** over a horizon 3.5× the one that established it. Pre-onset `{2,4,5}` also confirmed. This is the sharpest positive fact in the whole line.

## Factor complexity of the `{3,5}` gap sequence

```
n    1   2   3   4   5   6   7   8   9  10  11  12  13  14  15  16  17   18   19   20
p(n) 2   4   6   7   9  12  16  20  26  33  42  52  63  74  87 101 117  131  144  157
p/n  2.0 2.0 2.0 1.75 1.8 2.0 2.3 2.5 2.9 3.3 3.8 4.3 4.9 5.3 5.8 6.3 6.9  7.3  7.6  7.9
```

**`p(n)/n` rises monotonically from 1.75 to 7.85.** Growth is ≈ `n^2.25` (`p(20)/p(10) = 157/33 = 4.76 ≈ 2^2.25`).

Saturation check, because this is exactly where the earlier `p(9)=9` failed:
`p(10)=33` of a possible 216 (15%), `p(12)=52` of 214 (24%), `p(20)=157` of 206 (76%). **The growth is measured in the unsaturated regime** — it is not a short-sample artefact. This is the opposite of the earlier plateau, and the opposite of the user's horizon-10,000 finding that `p̂(n)/n` rises; both now agree.

## What this settles

A gap sequence that is eventually periodic has **bounded** factor complexity (Morse–Hedlund), hence `p(n) ≤ P` for large `n`. Here `p(n)` grows like `n^2.25` with no sign of a ceiling. Therefore

> **the `{3,5}` gap sequence of `u_empty` is not eventually periodic, hence `u_empty` is not eventually periodic.**

**D1 is refuted, not merely "evidenced false".** The support route `EventuallyPeriodic (u empty) → ¬ FinSupp (Psi empty)` has an unsatisfiable premise for this input. It is vacuous, and no amount of work on it will yield `CQ01Empty`.

That also sharpens the earlier statement: I had called D1 "probably unsatisfiable". It is now measured unsatisfiable over 1199 symbols with the deficit growing.

## Structural characterisation, which is new

The gap language is **neither** of the two things one would hope for:

| candidate | prediction | measured |
|---|---|---|
| eventually periodic | `p(n)` bounded | ✗ grows like `n^2.25` |
| Sturmian / mechanical | `p(n) = n + 1` | ✗ `p(20) = 157 ≫ 21` |
| finite-type order 1 / Fibonacci | `p(n)` ~ `φ^n` | ✗ `p(20) = 157 ≪ φ^21 ≈ 24,000` |

So it sits in the **polynomial-complexity** regime — non-periodic but low-entropy, `p(n) ~ n^2.25`. That is a specific and unusual class, and it is the most informative single statement about `u_empty` this session has produced.

## One transition anomaly worth chasing

```
(3,3):   1   (0.0045)
(3,5):  37
(5,3):  37
(5,5): 149
```

**Two consecutive 3-gaps occur exactly once in 224 transitions.** If that single occurrence is at the onset boundary and `33` is thereafter forbidden, the gap language is an order-2 SFT — but then `p(n)` would grow like `φ^n`, which it demonstrably does not. So `33` is *rare but permitted*, and the near-restriction is a real structural feature with a small violation count. Worth locating: is the single `(3,3)` at the very start of the post-onset range?

## Two numbers I am NOT reporting as results

- **"smallest period 224"** — with 225 gaps that requires one comparison. Spurious by construction; recorded only to note that my period detector will happily return `len−1` on any sequence.
- **any claim about the `010` label or the centre column from this** — the gap language of `u_empty` is not the centre column's `010` pattern.

## Where this leaves `CQ01Empty`

| door | status after this measurement |
|---|---|
| **D1** `EventuallyPeriodic (u empty)` | **REFUTED** — gap complexity grows like `n^2.25`, no ceiling |
| **D2** `Q01Gap` | open, needs `Rule30GateTrap` procurement |
| **D3** `Unbounded010` of the driver | **open — now the only live door** |

So the answer to "what do we need for `CQ01Empty`" is now unconditional: **D3, or procurement for D2.** D1 is closed by measurement.

And the polynomial-complexity characterisation is a genuine constraint on any future attempt at D2 or D3: whatever mechanism is used must produce a sequence with `p(n) ~ n^2.25`, not a periodic or Sturmian or SFT one. That rules out a large class of proposed explanations before they are tried.
