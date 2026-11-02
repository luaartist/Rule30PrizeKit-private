ClearAll[recon, a];
a[2] = 1;
a[_] = 0;
recon[a_, 0, r_Integer] := Boole[EvenQ[r]];
recon[a_, 1, r_Integer] := If[EvenQ[r], 1, 1 - a[Quotient[r, 2]]];
recon[a_, d_Integer, r_Integer] /; d >= 2 := recon[a, d, r] = BitXor[
  recon[a, d - 1, r + 1],
  BitOr[recon[a, d - 1, r], recon[a, d - 2, r]]
];

Print["Test carrier: b(2)=1, all other 0."];
Print["recon(d=0, r=0): ", recon[a, 0, 0]];
Print["recon(d=0, r=1): ", recon[a, 0, 1]];
Print["recon(d=0, r=2): ", recon[a, 0, 2]];
Print["recon(d=0, r=3): ", recon[a, 0, 3]];
Print["recon(d=1, r=3): ", recon[a, 1, 3]];
Print["recon(d=1, r=4): ", recon[a, 1, 4]];
Print["recon(d=2, r=3): ", recon[a, 2, 3]];
