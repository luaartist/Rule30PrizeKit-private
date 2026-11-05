(* Wolfram-first bounded audit of point-cloud projection and Schrödinger alignment. *)
ClearAll[rotation4, linearProjection4to3, diagonalSchrodinger4, minors2, centralProject4to3];
out = FileNameJoin[{DirectoryName[$InputFileName], "wolfram_alignment_results.json"}];

rotation4[i_Integer, j_Integer, angle_] := Module[{m = IdentityMatrix[4], c = Cos[angle], s = Sin[angle]},
  m[[i, i]] = c; m[[j, j]] = c; m[[i, j]] = -s; m[[j, i]] = s; m];

(* Exact matrix encoded by project4Dto3D[points,wScale:0.5] in the smaller notebook. *)
projectionMatrix = {{1, 0, 0, 1/2}, {0, 1, 0, 1/2}, {0, 0, 1, 1/2}};
linearProjection4to3[p_] := projectionMatrix . p;

diagonalSchrodinger4[energies_, t_] := DiagonalMatrix[Exp[-I t energies]];
minors2[a_, b_] := Flatten[Table[a[[i]] b[[j]] - a[[j]] b[[i]], {i, 1, Length[a]}, {j, i + 1, Length[a]}]];
centralProject4to3[q_, d_] := d Most[q]/(d - Last[q]);

checks = <||>;
add[name_, claim_, result_, details_: <||>] := AssociateTo[checks, name -> <|"claim" -> claim, "passed" -> TrueQ[result], "result" -> ToString[result, InputForm], "details" -> details|>];

(* Geometry of the source notebook. *)
r01 = rotation4[1, 2, theta]; r34 = rotation4[3, 4, 2 theta]; r = r01 . r34;
add["rotation_is_orthogonal", "The notebook's XY and ZW rotation preserves the Euclidean 4D norm.",
  FullSimplify[Transpose[r] . r == IdentityMatrix[4], Assumptions -> Element[theta, Reals]]];
add["linear_projection_formula", "The source projection is (x+w/2,y+w/2,z+w/2).",
  linearProjection4to3[{x, y, z, w}] == {x + w/2, y + w/2, z + w/2}];

(* The later central 4D->3D projection preserves the visible ray by construction. *)
q = {qx, qy, qz, qw};
add["central_projection_ray_collinearity", "For d != qw, the central projection is collinear with the visible qxyz ray.",
  FullSimplify[minors2[centralProject4to3[q, d], Most[q]] == {0, 0, 0},
    Assumptions -> Element[{qx, qy, qz, qw, d}, Reals] && d != qw]];


(* Explicit coordinate-as-amplitude encoding: exploratory, not supplied by source artifacts. *)
psi = {a, b, c, e}; scalarH = lambda IdentityMatrix[4];
uScalar = diagonalSchrodinger4[{lambda, lambda, lambda, lambda}, t];
add["scalar_hamiltonian_norm", "A scalar Hermitian Hamiltonian preserves the encoded vector norm.",
  FullSimplify[Conjugate[uScalar . psi] . (uScalar . psi) == Conjugate[psi] . psi,
    Assumptions -> Element[{a, b, c, e, lambda, t}, Reals]]];
add["scalar_hamiltonian_projection_alignment", "Global-phase Schrödinger evolution commutes with the linear projection up to the same global phase.",
  FullSimplify[linearProjection4to3[uScalar . psi] == Exp[-I lambda t] linearProjection4to3[psi],
    Assumptions -> Element[{a, b, c, e, lambda, t}, Reals]]];

(* Exact counterexample: a non-scalar Hermitian diagonal Hamiltonian breaks fixed projected-ray alignment. *)
psiCounter = {1, 1, 1, 1}; hCounter = {0, 1, 2, 3}; tCounter = Pi/2;
baseProjected = linearProjection4to3[psiCounter]; evolvedProjected = FullSimplify[linearProjection4to3[diagonalSchrodinger4[hCounter, tCounter] . psiCounter]];
counterMinors = FullSimplify[minors2[baseProjected, evolvedProjected]];
add["non_scalar_counterexample_not_collinear", "A Hermitian non-scalar Hamiltonian need not preserve the projected observer ray.",
  counterMinors != {0, 0, 0}, <|"base" -> (ToString[#, InputForm] & /@ baseProjected), "evolved" -> (ToString[#, InputForm] & /@ evolvedProjected), "minors" -> (ToString[#, InputForm] & /@ counterMinors)|>];
add["non_scalar_counterexample_norm_preserved", "The same counterexample preserves Hilbert norm even though projected alignment fails.",
  FullSimplify[Conjugate[diagonalSchrodinger4[hCounter, tCounter] . psiCounter] . (diagonalSchrodinger4[hCounter, tCounter] . psiCounter) == psiCounter . psiCounter]];

(* A point coordinate is not automatically a wavefunction. *)
encodingSpecified = False;
observerPlaneSpecified = False;
hamiltonianSpecifiedForCloud = False;


result = <|
  "wolfram_version" -> $Version,
  "source_model" -> "dali crosstrucutring-original.nb: 4D tesseract, XY/ZW rotations, linear 4D-to-3D projection",
  "projection_matrix" -> projectionMatrix,
  "scope" -> "Exact symbolic geometry plus an explicitly labeled exploratory coordinate-as-amplitude encoding",
  "source_defined_schrodinger_bridge" -> False,
  "required_missing_definitions" -> {"encode: PointCloudState -> HilbertState", "point-cloud Hamiltonian H", "observer/camera vector", "projection plane and alignment predicate"},
  "checks" -> checks,
  "all_checks_passed" -> And @@ Lookup[Values[checks], "passed"],
  "interpretation" -> <|
    "geometry" -> "Central perspective ray collinearity is an identity of that projection, not evidence of quantum evolution or an observer theorem.",
    "schrodinger" -> "Norm preservation does not imply projected-ray alignment. Alignment is automatic only for the tested scalar Hamiltonian/global phase; the exact non-scalar counterexample preserves norm but breaks collinearity.",
    "claim_boundary" -> "No source artifact defines the needed point-cloud-to-wavefunction encoding, cloud Hamiltonian, or observer plane. The control test therefore cannot validate a physical alignment claim."
  |>
|>;
Export[out, result, "RawJSON"];
Print[ExportString[result, "RawJSON", "Compact" -> False]];
If[TrueQ[result["all_checks_passed"]], Exit[0], Exit[1]];
