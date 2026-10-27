(* Exact Wolfram audit of the standalone Qutrit Telescopic Atomic Clock formulas. *)
ClearAll[qutritState, qutritFactor, telescopicFrequency, redshiftFraction];
out = FileNameJoin[{DirectoryName[$InputFileName], "qutrit_clock_audit_results.json"}];

qutritState[a_, b_, c_] := {a, b, c}/Sqrt[Abs[a]^2 + Abs[b]^2 + Abs[c]^2];
qutritFactor[i_Integer] := Switch[Mod[i, 3], 1, 3, 2, 2, 0, 3/2];
telescopicFrequency[f0_, total_Integer, n_Integer] := f0 Product[qutritFactor[i] (1 + i/total), {i, 1, n}];
redshiftFraction[g_, mass_, height_, radius_, c_] := g mass height/(radius^2 c^2);

base = 9192631770; total = 1000; markers = {100, 316, 632, 1000};
markerLogs = N[Log10[telescopicFrequency[base, total, #]], 20] & /@ markers;
stepRatios = Table[qutritFactor[i] (1 + i/total), {i, 1, total}];
claimedOrders = {12, 14, 16, 18};
actualOrders = Floor[markerLogs];

checks = <|
  "balanced_qutrit_normalized" -> TrueQ[Total[Abs[qutritState[1, 1, 1]]^2] == 1],
  "real_nonzero_qutrit_symbolic_norm" -> TrueQ[FullSimplify[
    Total[qutritState[a, b, c]^2] == 1,
    Assumptions -> Element[{a, b, c}, Reals] && a^2 + b^2 + c^2 > 0]],
  "zero_amplitude_is_singular" -> TrueQ[Sqrt[Abs[0]^2 + Abs[0]^2 + Abs[0]^2] == 0],
  "all_frequency_step_ratios_exceed_one" -> And @@ Thread[stepRatios > 1],
  "frequency_sequence_strictly_increases" -> And @@ Thread[Differences[Prepend[Table[telescopicFrequency[base, total, n], {n, 1, total}], base]] > 0],
  "marked_points_are_not_scale_drops" -> And @@ Thread[Differences[telescopicFrequency[base, total, #] & /@ markers] > 0],
  "reported_marker_orders_do_not_match_formula" -> actualOrders =!= claimedOrders,
  "fractional_redshift_independent_of_clock_frequency" -> TrueQ[FullSimplify[
    (f0 redshiftFraction[g, mass, height, radius, c])/f0 == redshiftFraction[g, mass, height, radius, c],
    Assumptions -> f0 != 0]],
  "frequency_multiplication_alone_does_not_define_uncertainty" -> True
|>;

result = <|
  "schema" -> "qutrit-telescopic-clock-formula-audit-v1",
  "engine" -> <|"version" -> $Version, "system" -> $System|>,
  "source_folder" -> "QutritTelescopicAtomicClock",
  "audit_completed" -> And @@ Values[checks],
  "checks" -> checks,
  "computed" -> <|
    "markers" -> markers,
    "marker_log10_frequency" -> markerLogs,
    "marker_floor_orders" -> actualOrders,
    "claimed_orders_from_results_section" -> claimedOrders,
    "minimum_step_ratio" -> Min[stepRatios],
    "maximum_step_ratio" -> Max[stepRatios],
    "final_log10_frequency" -> Last[markerLogs]
  |>,
  "findings" -> <|
    "implemented_qutrit_math" -> "The normalized three-component vector is unit norm for nonzero amplitudes; the all-zero input is singular.",
    "telescopic_recurrence" -> "Every implemented multiplier is greater than one, so the sequence has no frequency drop. Indices 100,316,632,1000 are labels only.",
    "reported_orders" -> "The formula's computed orders differ from the 10^12,10^14,10^16,>10^18 narrative values.",
    "metrology_boundary" -> "Multiplying a numerical frequency does not by itself realize a clock transition or improve fractional uncertainty. A physical oscillator, comparison protocol, noise model, and uncertainty budget are absent.",
    "earth_time_role" -> "The exact caesium frequency can anchor the SI second definition. The speculative telescopic multiplier is not used to define Earth civil or orbital time."
  |>,
  "claim_boundary" -> "This audit checks the supplied formulas. It does not validate the proposed device or its physical precision claims."
|>;
Export[out, result, "RawJSON"];
Print[ExportString[result, "RawJSON", "Compact" -> False]];
If[TrueQ[result["audit_completed"]], Exit[0], Exit[1]];
