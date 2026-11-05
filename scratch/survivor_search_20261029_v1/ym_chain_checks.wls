(* Concrete checks of the arithmetic chain in D:\Yang-Mills-Mass-Gap-B (main.tex ~L1842-1888,
   Rule30FadedMemoryReservoir.lean L973-996).  No claim about physics; only whether the numbers do what the text says. *)
Print["== 1. kappa* = -b0 M^2 / b1 with the text's inputs =="];
k1 = -11 45.7^2/3.35;                       Print["b1=3.35,  M=45.7      : ", k1, "   (text says -6847.56)"];
b1pi = N[Pi (1 + 11/248)];                  Print["b1 = Pi(1+11/248) = ", b1pi, "   (text writes 3.28 ~ 3.35)"];
Print["kappa with b1=Pi(1+11/248), M=45.7: ", -11 45.7^2/b1pi];
Print["M needed for -6847.56 with b1=3.35: ", Sqrt[6847.56 3.35/11], "   ; 137/3 = ", N[137/3]];
Print["kappa at M=137/3, b1=3.35: ", -11 (137/3.)^2/3.35];
Print["\n== 2. mass gap chain =="];
Print["4 x 1710 = ", 4*1710, " ; 6847.56/6840 - 1 = ", N[6847.56/6840 - 1]];
Print["6847.56/15 = ", 6847.56/15, " ; 6840/15 = ", 6840/15, " ; 729/15 = ", 729/15., " (text: 'ratio 729/48.6')"];
Print["150+226+81 = ", 150 + 226 + 81];
Print["45.7 GeV in MeV = ", 45.7*1000, " vs 457 MeV: ratio ", 45.7*1000/457];
Print["\n== 3. the 729 structure =="];
Print["|H(Z/9Z)| = 9^3 = ", 9^3, " = 3^6 = ", 3^6, " ; 22+707 = ", 22 + 707, " ; 729-3 = ", 729 - 3];
Print["2*707^2 = ", 2*707^2, "  ~ 10^6 ;  1000/Sqrt[2] = ", N[1000/Sqrt[2], 6], "   -> 707 is ~1000/sqrt2 (a 45-degree artifact?)"];
Print["arctan(726/707) deg = ", N[ArcTan[726/707]/Degree, 8], " ; arctan(1.0269) vs 45.7: delta = ", N[ArcTan[726/707]/Degree - 45.7, 5]];
Print["\n== 4. structure that IS checkable: Rule 30 ANF =="];
f = BooleanConvert[Xor[l, Or[c, r]], "ANF"];
Print["Rule 30 (l xor (c or r)) in ANF over GF(2): ", f];
Print["truth-table check vs rule number: ", And @@ Flatten@Table[Boole[Xor[l == 1, (c == 1) || (r == 1)]] == IntegerDigits[30, 2, 8][[8 - (4 l + 2 c + r)]], {l, 0, 1}, {c, 0, 1}, {r, 0, 1}]];
(* Heisenberg group over Z/m: (a,b,z)(a',b',z') = (a+a', b+b', z+z'+a b') ; order m^3 *)
heis[m_] := Tuples[Range[0, m - 1], 3];
Print["|H(Z/2)| = ", Length@heis[2], " (the cr term is exactly the Heisenberg cocycle a*b' over Z/2);  |H(Z/9)| = ", Length@heis[9]];
