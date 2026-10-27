(* Wolfram-first Earth-time reference verification. Exact arithmetic only. *)
ClearAll[leapYearQ, daysInYear, daysBeforeYear, nextCivilDay, validCivilDayQ,
  serialCivilDay, phaseDegrees, addCheck];

$MaxExtraPrecision = 10000;
outputPath = FileNameJoin[{DirectoryName[$InputFileName], "wolfram_results.json"}];

leapYearQ[y_Integer] := Divisible[y, 4] && (!Divisible[y, 100] || Divisible[y, 400]);
daysInYear[y_Integer] := If[leapYearQ[y], 366, 365];
daysBeforeYear[y_Integer] := 365 (y - 1) + Quotient[y - 1, 4] - Quotient[y - 1, 100] + Quotient[y - 1, 400];
validCivilDayQ[{y_Integer, d_Integer}] := y >= 1 && 1 <= d <= daysInYear[y];
nextCivilDay[{y_Integer, d_Integer}] := If[d < daysInYear[y], {y, d + 1}, {y + 1, 1}];
serialCivilDay[{y_Integer, d_Integer}] := daysBeforeYear[y] + d - 1;
phaseDegrees[elapsed_, period_] /; elapsed >= 0 && period > 0 := 360 Mod[elapsed, period]/period;

checks = <||>;
addCheck[name_String, method_String, claim_String, result_, details_: <||>] :=
  AssociateTo[checks, name -> <|
    "method" -> method,
    "claim" -> claim,
    "passed" -> TrueQ[result],
    "result" -> ToString[result, InputForm],
    "details" -> details
  |>];

(* Exact Gregorian identities. *)
leapsIn400 = Count[Range[2000, 2399], y_ /; leapYearQ[y]];
daysIn400 = Total[daysInYear /@ Range[2000, 2399]];
addCheck["gregorian_leaps_per_400", "Exact enumeration", "There are 97 leap years in a Gregorian 400-year block.", leapsIn400 == 97,
  <|"observed" -> leapsIn400|>];
addCheck["gregorian_days_per_400", "Exact integer sum", "A Gregorian 400-year block contains 146097 civil days.", daysIn400 == 146097,
  <|"observed" -> daysIn400|>];
addCheck["gregorian_mean_year", "Exact rational arithmetic", "The Gregorian mean is exactly 146097/400 = 365.2425 nominal civil days.",
  146097/400 == 3652425/10000, <|"exact" -> ToString[146097/400, InputForm]|>];

(* Periodicity of the leap rule, checked over a complete residue system.
   Because the rule depends only on residues mod 4, 100, and 400, this finite
   residue check establishes its period-400 identity for every integer year. *)
leapRulePeriodResidues = And @@ Table[leapYearQ[y] === leapYearQ[y + 400], {y, 1, 400}];
addCheck["leap_rule_period_400", "Complete residue system modulo 400", "leapYearQ[y+400] = leapYearQ[y] for every positive integer y.",
  leapRulePeriodResidues, <|"residues_checked" -> 400, "reason" -> "Predicate depends only on divisibility by 4, 100, and 400."|>];

(* One-step invariant proof by exhaustive branch domains.
   For every year class, daysInYear is either 365 or 366. The interior and
   rollover arithmetic are independent of the divisibility predicate once L is fixed. *)
interiorPreservation = And @@ Flatten@Table[
  validCivilDayQ[{y, d}] && nextCivilDay[{y, d}] === {y, d + 1} && validCivilDayQ[nextCivilDay[{y, d}]],
  {y, 2000, 2399}, {d, 1, daysInYear[y] - 1}];
rolloverPreservation = And @@ Table[
  validCivilDayQ[{y, daysInYear[y]}] && nextCivilDay[{y, daysInYear[y]}] === {y + 1, 1} &&
    validCivilDayQ[nextCivilDay[{y, daysInYear[y]}]], {y, 2000, 2399}];
addCheck["civil_day_interior_preservation", "Complete Gregorian 400-year residue block", "Every valid nonterminal civil day advances to another valid day.",
  interiorPreservation, <|"days_checked" -> (daysIn400 - 400)|>];
addCheck["civil_day_rollover_preservation", "Complete Gregorian 400-year residue block", "Every final day of a year advances to day 1 of the next year.",
  rolloverPreservation, <|"years_checked" -> 400|>];

(* Serial coordinate increments exactly once for all days in one full period;
   period-400 calendar identity lifts the result to all positive Gregorian years. *)
serialIncrement = And @@ Flatten@Table[
  serialCivilDay[nextCivilDay[{y, d}]] == serialCivilDay[{y, d}] + 1,
  {y, 2000, 2399}, {d, 1, daysInYear[y]}];
addCheck["serial_day_step_homomorphism", "Complete Gregorian 400-year residue block plus period-400 rule", "serialCivilDay[nextCivilDay[s]] = serialCivilDay[s] + 1 for every valid civil day s.",
  serialIncrement, <|"states_checked" -> daysIn400|>];

shift400 = And @@ Table[daysBeforeYear[y + 400] - daysBeforeYear[y] == 146097, {y, 1, 400}];
addCheck["serial_day_400_year_shift", "Complete residue system modulo 400", "daysBeforeYear[y+400] - daysBeforeYear[y] = 146097 for every positive integer y.",
  shift400, <|"residues_checked" -> 400|>];

(* Explicit separation of angular coordinates and calendar/orbit quantities. *)
tropicalDays = 365242/1000; (* NASA reported rounded reference 365.242 days. *)
siderealOrbitDays = 365256/1000;
siderealRotationHours = 239345/10000;
addCheck["angular_calendar_separation", "Exact integer comparison", "360 angular bins are neither a 365-day common year nor a 366-day leap year.",
  360 != 365 && 360 != 366, <|"angular_bins" -> 360, "civil_year_lengths" -> {365, 366}|>];
addCheck["tropical_phase_at_365", "Exact rational phase mapping", "At 365 nominal days, a 365.242-day reference period has phase strictly between 359 and 360 degrees.",
  359 < phaseDegrees[365, tropicalDays] < 360,
  <|"exact_phase_degrees" -> ToString[phaseDegrees[365, tropicalDays], InputForm]|>];
addCheck["phase_wrap_at_period", "Exact modular arithmetic", "Phase wraps to zero at an explicitly supplied period.",
  phaseDegrees[tropicalDays, tropicalDays] == 0 && phaseDegrees[siderealOrbitDays, siderealOrbitDays] == 0];
addCheck["rotation_orbit_distinct", "Exact comparison of reported rounded references", "Nominal 24-hour day, sidereal rotation, tropical orbit, and sidereal orbit are distinct reference quantities.",
  siderealRotationHours != 24 && tropicalDays != siderealOrbitDays,
  <|"sidereal_rotation_hours" -> ToString[siderealRotationHours, InputForm], "tropical_days" -> ToString[tropicalDays, InputForm], "sidereal_orbit_days" -> ToString[siderealOrbitDays, InputForm]|>];

allPassed = And @@ Lookup[Values[checks], "passed"];
result = <|
  "schema" -> "earth-time-wolfram-verification-v1",
  "engine" -> <|"version" -> $Version, "system" -> $System|>,
  "arithmetic" -> "exact integer/rational unless explicitly described as a reported rounded measurement",
  "references" -> <|
    "BIPM_second" -> "https://bipm.org/en/si-base-units/second",
    "NASA_earth_fact_sheet" -> "https://nssdc.gsfc.nasa.gov/planetary/factsheet/earthfact.html",
    "USNO_leap_years" -> "https://aa.usno.navy.mil/faq/leap_years"
  |>,
  "checks" -> checks,
  "all_passed" -> allPassed,
  "induction_corollary" -> <|
    "statement" -> "The civil-day validity and serial-increment properties were checked over a complete Gregorian 400-year residue block and lifted using the period-400 identities; natural-number induction then yields the civil-day result for every iterate.",
    "status" -> "exact finite residue verification plus an explicit mathematical lifting argument; not a theorem-prover proof, not the full SI-second checkpoint invariant, and not a claim that calendar conventions prove physical time exists"
  |>,
  "claim_boundary" -> <|
    "formal" -> "Gregorian arithmetic and 360-degree phase arithmetic within the stated definitions",
    "empirical" -> "NASA rounded Earth rotation/orbit reference values",
    "conventional" -> "SI/civil units, Gregorian calendar, degree coordinate",
    "not_established" -> "metaphysical existence of time, physical eternity, or a Rule-30 theorem"
  |>
|>;
Export[outputPath, result, "RawJSON"];
Print[ExportString[result, "RawJSON", "Compact" -> False]];
If[!allPassed, Exit[1], Exit[0]];
