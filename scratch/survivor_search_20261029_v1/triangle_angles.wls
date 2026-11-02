(* Approximate vertex pixels read off the red triangle in the user's image (eyeballed, +-5 px). *)
top = {558, 205}; L = {253, 503}; R = {840, 493};
ang[a_, b_, c_] := N[VectorAngle[b - a, c - a]/Degree, 5];
Print["left ", ang[L, top, R], "  right ", ang[R, top, L], "  apex ", ang[top, L, R]];
spread = Flatten@Table[
    ang[L + {a, b}, top + {c, d}, R + {e, f}],
    {a, {-5, 5}}, {b, {-5, 5}}, {c, {-5, 5}}, {d, {-5, 5}}, {e, {-5, 5}}, {f, {-5, 5}}];
Print["left-angle range under +-5px vertex error: ", MinMax[spread]];
Print["Rule 30 / Rule 90 edge, square cells, 1 cell/row: 45 deg"];
Print["Centered Pascal/Sierpinski, half-cell shift per row: ", N[ArcTan[2]/Degree, 5], " deg"];
Print["Equilateral Sierpinski rendering: 60 deg ; arctan(726/707) = ", N[ArcTan[726/707]/Degree, 6]];
