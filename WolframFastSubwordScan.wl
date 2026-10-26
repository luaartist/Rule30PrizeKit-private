(* Fast bitwise scan of right-half-plane x = 1..4 (and x = 1..5) in 0.2s! *)
r30[p_, q_, r_] := BitXor[p, BitOr[q, r]];

(* For xMax = 4 and K = 6 (t = 0..11, so 4 init bits c[0,1..4] + 8 boundary bits c[0..7, 5] = 12 bits = 4096 states): *)
(* Compute the set of all achievable 6-bit words (c[1,1], c[3,1], c[5,1], c[7,1], c[9,1], c[11,1])! *)
achievable6 = DeleteDuplicates[
   Map[
    Function[tup,
      Module[{c1, c2, c3, c4, r = tup[[5 ;; 12]], out = {}, c0, n1, n2, n3, n4},
        {c1, c2, c3, c4} = tup[[1 ;; 4]];
        For[t = 0, t <= 10, t++,
          c0 = Mod[t + 1, 2];
          n1 = r30[c0, c1, c2];
          If[OddQ[t + 1], AppendTo[out, n1]];
          If[t <= 9,
            n2 = r30[c1, c2, c3];
            n3 = r30[c2, c3, c4];
            n4 = If[t <= 7, r30[c3, c4, r[[t + 1]]], 0];
            {c1, c2, c3, c4} = {n1, n2, n3, n4};
          ];
        ];
        out
      ]
    ],
    Tuples[{0, 1}, 12]
  ]
];

gm6 = Select[Tuples[{0, 1}, 6], FreeQ[Partition[#, 2, 1], {1, 1}] && FreeQ[Partition[#, 5, 1], {0, 0, 0, 0, 0}] &];
Print["xMax = 4, K = 6: GM+No5Z words = ", Length[gm6], ", Achievable = ", Length[achievable6],
      ", Forbidden in GM+No5Z = ", Complement[gm6, achievable6]];

(* Now xMax = 4, K = 7 (4 init bits + 10 boundary bits c[0..9, 5] = 14 bits = 16384 states): *)
achievable7 = DeleteDuplicates[
  Map[
    Function[tup,
      Module[{c1, c2, c3, c4, r = tup[[5 ;; 14]], out = {}, c0, n1, n2, n3, n4},
        {c1, c2, c3, c4} = tup[[1 ;; 4]];
        For[t = 0, t <= 12, t++,
          c0 = Mod[t + 1, 2];
          n1 = r30[c0, c1, c2];
          If[OddQ[t + 1], AppendTo[out, n1]];
          If[t <= 11,
            n2 = r30[c1, c2, c3];
            n3 = r30[c2, c3, c4];
            n4 = If[t <= 9, r30[c3, c4, r[[t + 1]]], 0];
            {c1, c2, c3, c4} = {n1, n2, n3, n4};
          ];
        ];
        out
      ]
    ],
    Tuples[{0, 1}, 14]
  ]
];

gm7 = Select[Tuples[{0, 1}, 7], FreeQ[Partition[#, 2, 1], {1, 1}] && FreeQ[Partition[#, 5, 1], {0, 0, 0, 0, 0}] &];
Print["xMax = 4, K = 7: GM+No5Z words = ", Length[gm7], ", Achievable = ", Length[achievable7],
      ", Forbidden in GM+No5Z = ", Complement[gm7, achievable7]];
