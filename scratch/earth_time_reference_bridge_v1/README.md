# Earth-Time Reference Bridge v1

This scratch model gives the visualization and proof work an explicit Earth-relative clock without using `365` or `360` as evidence that physical time exists.

## Four separate layers

| Layer | Meaning | Status |
|---|---|---|
| SI second | Fixed caesium-133 frequency convention | Defined international measurement standard |
| Nominal civil day | 86,400 SI seconds | Unit/calendar convention |
| Earth rotation and orbit | Sidereal rotation `23.9345 h`; tropical year `365.242 d`; sidereal orbit `365.256 d` | NASA reported measured reference values |
| Gregorian year | 365 or 366 civil days; 97 leap days per 400 years | Civil calendar algorithm |
| 360 degrees | Full-turn coordinate divided into 360 bins | Mathematical/angular convention |

Sources:

- BIPM SI second: https://bipm.org/en/si-base-units/second
- NASA Earth Fact Sheet: https://nssdc.gsfc.nasa.gov/planetary/factsheet/earthfact.html
- U.S. Naval Observatory leap-year rule: https://aa.usno.navy.mil/faq/leap_years

## Corrections to the proposed interpretation

- A common Gregorian year has 365 days, but a leap year has 366.
- The Gregorian cycle continues across unbounded year labels; 365 is not a maximum value of time.
- Earth’s tropical year is approximately 365.242 days, not exactly 365 days.
- The sidereal orbital period and tropical year are different measured quantities.
- Earth’s nominal 24-hour day and approximately 23.9345-hour sidereal rotation period are different reference quantities.
- A sphere or turn uses 360 degrees by convention. The number 360 does not derive the number of days in a year.

The supplied external image `C:\Users\walla\source\repos\website_documentation_and_review_notes_gitignored\Screenshots\365_days_earth_eternity.png` (SHA-256 `6851ab44d4a320c79fe73d4edc5e2d91f4a89ffddc203a683cbb00d8d92d7da9`) is a finite graph-distance/correlation screenshot containing the argument `365`. That argument could be a graph vertex identifier rather than a step count. The image can motivate a recurrence hypothesis, but it does not establish a limit as `t → ∞`. The producing Wolfram source was not found in the inspected download.

## Induction target

For the software calendar transition, define:

```text
I(s) :=
  year(s) ≥ 1
  and 1 ≤ dayOrdinal(s) ≤ daysInYear(year(s))
  and 0 ≤ secondOfDay(s) < 86400
  and elapsedSeconds(s) ∈ ℕ
  and referenceDigest(s) = hash(reference model)
```

The code checks `I(s)` before and after every `step_si_second`. The intended formal theorem is:

```text
I(s₀)
∀ s, I(s) → I(step(s))
therefore ∀ n : ℕ, I(iterate step n s₀)
```

That theorem would establish the validity of the reference-state representation for every natural-number step. It would not prove a metaphysical claim that time exists. It would prove that the chosen clock representation remains internally valid under its update rule.

## Portable checkpoint

The checkpoint stores:

```text
Gregorian civil label
second within nominal civil day
unbounded elapsed SI-second counter
reference-model digest
payload SHA-256
```


The checkpoint SHA-256 is an unkeyed checksum. It detects accidental changes when the hash is not recomputed, but it does not authenticate a writer. A signed checkpoint or MAC with an external trust root would be required for adversarial integrity.

Changing the reference model invalidates old checkpoints unless they are migrated explicitly.

## Bounded tests

The test suite covers:

- Gregorian century and 400-year leap rules;
- the complete 146,097-day Gregorian 400-year cycle;
- common-year and leap-year boundaries;
- nominal second/day rollover;
- distinction between 360 angular bins and 365/366 calendar days;
- phase mapping using an explicitly supplied measured period;
- checkpoint round-trip, checksum detection of accidental or stale-hash corruption, and reference invalidation;
- a 100,000-step invariant prefix.

Finite tests support implementation confidence. They are not a substitute for the induction theorem.

## Wolfram-first verification

`earth_time_reference.wls` is the primary symbolic/exact-arithmetic artifact. Wolfram Engine 14.2 verified:

- 97 leap years and 146,097 days per Gregorian 400-year cycle;
- exact mean `146097/400 = 365.2425` nominal civil days;
- period-400 leap-rule and serial-day shift identities over a complete residue system;
- validity preservation for all 146,097 civil-day states in a complete Gregorian cycle;
- `serialCivilDay[nextCivilDay[s]] = serialCivilDay[s] + 1` over that cycle, which combines with the period-400 identity and natural-number induction;
- separation of 360 angular bins from 365/366 civil-year lengths;
- exact rational phase behavior for the explicitly supplied NASA rounded orbit references.

The machine-readable export is `wolfram_results.json`. Only after `all_passed` was true did `verify_wolfram_portability.py` compare the export with the Python implementation. That portability check also passed. Wolfram symbolic computation is stronger evidence than spot-checking the same identities in Python, but it remains a computer-algebra verification under explicit definitions, not a proof that physical time exists.
