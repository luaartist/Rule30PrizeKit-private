import Ruliology.CellularAutomata.Rule30PeriodTwoSideways

/-!
# Certified `no-33` (Delta = 6) and `no-3553` (Delta = 16) Forbidden-Word Law for `u empty` (`s >= 155`)

Unconditional Lean 4.35.0 kernel-checked proof (`decide +kernel`, zero `sorry`, zero `native_decide`)
showing that on the `w = 16` closed sink SCC (`trapCert311`, `1,570` states from `t = 311`, `s = 155`),
every black cell of `u empty` from `s = 155` onward obeys `{3, 5}` gaps and NEVER produces:
- `3-3` (`u empty s = true -> u empty (s+3) = true -> u empty (s+6) = false`), or
- `3-5-5-3` (`u empty s = true -> u empty (s+3) = true -> u empty (s+8) = true -> u empty (s+13) = true -> u empty (s+16) = false`).
-/

namespace Ruliology.CellularAutomata
namespace Rule30UTrapForbiddenWords

open Rule30Jen Rule30ZeroBoundary Rule30Ether Rule30PeriodTwoCoupled Rule30PeriodTwoSideways

theorem testBit_toNat (b : Bool) (i : Nat) : b.toNat.testBit i = (decide (i = 0) && b) := by
  cases b <;> cases i <;> simp [Bool.toNat, Nat.testBit_succ]

theorem altCol_succ (t : Nat) : altCol (t + 1) = !(altCol t) := by
  unfold altCol
  rcases Nat.mod_two_eq_zero_or_one t with h | h
  · rw [show (t + 1) % 2 = 1 by omega, h]; rfl
  · rw [show (t + 1) % 2 = 0 by omega, h]; rfl

def stepRowNat (cNext : Bool) (r : Nat) : Nat :=
  ((((r <<< 1) ^^^ (r ||| (r >>> 1))) >>> 1) <<< 1) ||| cNext.toNat

def rowNat : Nat → Nat
  | 0 => 1
  | t + 1 => stepRowNat (altCol (t + 1)) (rowNat t)

theorem testBit_stepRowNat_zero (cNext : Bool) (r : Nat) :
    (stepRowNat cNext r).testBit 0 = cNext := by
  unfold stepRowNat
  rw [Nat.testBit_or, Nat.testBit_shiftLeft, testBit_toNat]
  simp

theorem testBit_stepRowNat_succ (cNext : Bool) (r q : Nat) :
    (stepRowNat cNext r).testBit (q + 1) =
      rule (r.testBit q) (r.testBit (q + 1)) (r.testBit (q + 2)) := by
  unfold stepRowNat rule
  rw [Nat.testBit_or, Nat.testBit_shiftLeft, Nat.testBit_shiftRight, Nat.testBit_xor,
    Nat.testBit_or, Nat.testBit_shiftLeft, Nat.testBit_shiftRight, testBit_toNat]
  have h1 : decide (q + 1 ≥ 1) = true := decide_eq_true (by omega)
  have h0 : decide (q + 1 = 0) = false := decide_eq_false (by omega)
  rw [h1, h0]
  simp [show q + 1 - 1 = q by omega, show 1 + q = q + 1 by omega,
    show 1 + (q + 1) = q + 2 by omega]

theorem rowNat_testBit : ∀ t p : Nat, (rowNat t).testBit p = drv altCol empty t p
  | 0, 0 => by decide
  | 0, p + 1 => by
    show (1 : Nat).testBit (p + 1) = drv altCol empty 0 (p + 1)
    simp [Nat.testBit_succ, empty, drv]
  | t + 1, 0 => by
    rw [rowNat, testBit_stepRowNat_zero, drv_col0]
  | t + 1, p + 1 => by
    rw [rowNat, testBit_stepRowNat_succ, rowNat_testBit t p, rowNat_testBit t (p + 1),
      rowNat_testBit t (p + 2)]
    rfl

def mask16 (t : Nat) : Nat := (rowNat t >>> 1) % 65536

theorem mask16_lt (t : Nat) : mask16 t < 65536 := Nat.mod_lt _ (by decide)

theorem testBit_mask16 (t k : Nat) (hk : k < 16) :
    (mask16 t).testBit k = drv altCol empty t (k + 1) := by
  unfold mask16
  rw [show (65536 : Nat) = 2 ^ 16 by decide, Nat.testBit_mod_two_pow,
    decide_eq_true hk, Bool.true_and, Nat.testBit_shiftRight, rowNat_testBit, Nat.add_comm]

theorem rowNat_311_mask : mask16 311 = 38682 := by
  unfold mask16
  decide +kernel

theorem u_empty_154_157 :
    u empty 151 = true ∧ u empty 152 = false ∧ u empty 153 = false ∧
    u empty 154 = true ∧ u empty 155 = false ∧ u empty 156 = false ∧
    u empty 157 = true ∧ u empty 158 = false ∧ u empty 159 = false ∧
    u empty 160 = false ∧ u empty 161 = false ∧ u empty 162 = true := by
  unfold u
  simp only [← testBit_mask16 _ 0 (by decide), mask16]
  decide +kernel

def step16 (e x : Bool) (m : Nat) : Nat :=
  (((m <<< 1) ||| e.toNat) ^^^ (m ||| (m >>> 1) ||| (x.toNat <<< 15))) % 65536

theorem step16_lt (e x : Bool) (m : Nat) : step16 e x m < 65536 := Nat.mod_lt _ (by decide)

theorem testBit_step16 (e x : Bool) (m : Nat) (hm : m < 65536) (k : Nat) (hk : k < 16) :
    (step16 e x m).testBit k =
      rule (if k = 0 then e else m.testBit (k - 1)) (m.testBit k)
        (if k + 1 = 16 then x else m.testBit (k + 1)) := by
  unfold step16 rule
  rw [show (65536 : Nat) = 2 ^ 16 by decide, Nat.testBit_mod_two_pow,
    decide_eq_true hk, Bool.true_and, Nat.testBit_xor, Nat.testBit_or, Nat.testBit_or,
    Nat.testBit_or, Nat.testBit_shiftLeft, Nat.testBit_shiftRight, Nat.testBit_shiftLeft,
    testBit_toNat, testBit_toNat, Nat.add_comm 1 k]
  by_cases h0 : k = 0
  · subst h0; simp
  · by_cases h1 : k + 1 = 16
    · have hk15 : k = 15 := by omega
      subst hk15
      have hb : m.testBit 16 = false := Nat.testBit_lt_two_pow (by simpa using hm)
      simp [hb]
    · have hge1 : k ≥ 1 := by omega
      have hlt15 : ¬ (k ≥ 15) := by omega
      simp [h0, h1, hge1, hlt15]

theorem mask16_succ (t : Nat) :
    step16 (altCol t) (drv altCol empty t 17) (mask16 t) = mask16 (t + 1) := by
  apply Nat.eq_of_testBit_eq
  intro k
  by_cases hk : k < 16
  · rw [testBit_step16 _ _ _ (mask16_lt t) k hk, testBit_mask16 (t + 1) k hk]
    show rule (if k = 0 then altCol t else (mask16 t).testBit (k - 1))
        ((mask16 t).testBit k)
        (if k + 1 = 16 then drv altCol empty t 17 else (mask16 t).testBit (k + 1)) =
      rule (drv altCol empty t k) (drv altCol empty t (k + 1)) (drv altCol empty t (k + 2))
    have hl : (if k = 0 then altCol t else (mask16 t).testBit (k - 1)) = drv altCol empty t k := by
      split
      · rename_i h0; subst h0; exact (drv_col0 _ _ t).symm
      · rename_i h0; rw [testBit_mask16 t (k - 1) (by omega), show k - 1 + 1 = k by omega]
    have hc : (mask16 t).testBit k = drv altCol empty t (k + 1) := testBit_mask16 t k hk
    have hr : (if k + 1 = 16 then drv altCol empty t 17 else (mask16 t).testBit (k + 1)) =
        drv altCol empty t (k + 2) := by
      split
      · rename_i h1; rw [show k + 2 = 17 by omega]
      · rename_i h1; rw [testBit_mask16 t (k + 1) (by omega), show k + 1 + 1 = k + 2 by omega]
    rw [hl, hc, hr]
  · have hb1 : (step16 (altCol t) (drv altCol empty t 17) (mask16 t)).testBit k = false := by
      apply Nat.testBit_lt_two_pow
      calc step16 (altCol t) (drv altCol empty t 17) (mask16 t) < 65536 := step16_lt _ _ _
        _ = 2 ^ 16 := by decide
        _ ≤ 2 ^ k := Nat.pow_le_pow_right (by decide) (by omega)
    have hb2 : (mask16 (t + 1)).testBit k = false := by
      apply Nat.testBit_lt_two_pow
      calc mask16 (t + 1) < 65536 := mask16_lt (t + 1)
        _ = 2 ^ 16 := by decide
        _ ≤ 2 ^ k := Nat.pow_le_pow_right (by decide) (by omega)
    rw [hb1, hb2]

def hasTag (m k : Nat) : Bool := (m >>> k) % 2 == 1

theorem hasTag_of_preserve (ti tj : Nat)
    (hp : ((!(hasTag ti 0) || hasTag tj 0) &&
           (!(hasTag ti 1) || hasTag tj 1) &&
           (!(hasTag ti 2) || hasTag tj 2) &&
           (!(hasTag ti 3) || hasTag tj 3)) = true)
    (h : Nat) (hh : h < 4) (ht : hasTag ti h = true) : hasTag tj h = true := by
  simp only [Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true'] at hp
  have h0123 : h = 0 ∨ h = 1 ∨ h = 2 ∨ h = 3 := by omega
  rcases h0123 with rfl | rfl | rfl | rfl
  · rcases hp.1.1.1 with hn | hy
    · rw [ht] at hn; cases hn
    · exact hy
  · rcases hp.1.1.2 with hn | hy
    · rw [ht] at hn; cases hn
    · exact hy
  · rcases hp.1.2 with hn | hy
    · rw [ht] at hn; cases hn
    · exact hy
  · rcases hp.2 with hn | hy
    · rw [ht] at hn; cases hn
    · exact hy

structure TagTrapCert where
  stateP : Nat
  nextP : Nat

namespace TagTrapCert

def gState (C : TagTrapCert) (i : Nat) : Nat := (C.stateP >>> (24 * i)) % 16777216
def gNext  (C : TagTrapCert) (i : Nat) : Nat := (C.nextP  >>> (22 * i)) % 4194304

def nodeMask (C : TagTrapCert) (i : Nat) : Nat  := C.gState i % 65536
def nodePar  (C : TagTrapCert) (i : Nat) : Bool := (C.gState i >>> 16) % 2 == 1
def nodeC    (C : TagTrapCert) (i : Nat) : Nat  := (C.gState i >>> 17) % 8
def nodeTag  (C : TagTrapCert) (i : Nat) : Nat  := (C.gState i >>> 20) % 16
def nodeNext (C : TagTrapCert) (i : Nat) (x : Bool) : Nat :=
  let vn := C.gNext i
  if x then (vn >>> 11) % 2048 else vn % 2048

def preserve4 (ti tj : Nat) : Bool :=
  (!(hasTag ti 0) || hasTag tj 0) &&
  (!(hasTag ti 1) || hasTag tj 1) &&
  (!(hasTag ti 2) || hasTag tj 2) &&
  (!(hasTag ti 3) || hasTag tj 3)

def tagClosed (ti tj : Nat) (e : Bool) (c : Nat) (blk : Bool) : Bool :=
  if !e || !blk then
    preserve4 ti tj
  else if c == 2 then
    !(hasTag ti 1) && !(hasTag ti 3) && hasTag tj 1
  else if c == 4 then
    (!(hasTag ti 0) || hasTag tj 0) &&
    (!(hasTag ti 1) || hasTag tj 2) &&
    (!(hasTag ti 2) || hasTag tj 3) &&
    (!(hasTag ti 3) || hasTag tj 0)
  else false

def checkEdge (C : TagTrapCert) (m : Nat) (e : Bool) (c ti : Nat) (x : Bool) (j : Nat) : Bool :=
  let jm := C.nodeMask j
  let je := C.nodePar j
  let jc := C.nodeC j
  let tj := C.nodeTag j
  let blk := (jm % 2 == 1)
  decide (j < 1570) &&
  (jm == step16 e x m) &&
  (je == !e) &&
  (if e then
     if blk then (c == 2 || c == 4) && (jc == 0)
     else decide (c < 4) && (jc == c + 1)
   else jc == c) &&
  tagClosed ti tj e c blk

def checkNode (C : TagTrapCert) (i : Nat) : Bool :=
  let m := C.nodeMask i
  let e := C.nodePar i
  let c := C.nodeC i
  let ti := C.nodeTag i
  decide (c < 5) &&
  C.checkEdge m e c ti false (C.nodeNext i false) &&
  C.checkEdge m e c ti true  (C.nodeNext i true)

def checkAll (C : TagTrapCert) : Nat → Bool
  | 0 => true
  | n + 1 => C.checkAll n && C.checkNode n

theorem checkAll_spec (C : TagTrapCert) :
    ∀ n i, i < n → C.checkAll n = true → C.checkNode i = true
  | 0, _, hi, _ => absurd hi (Nat.not_lt_zero _)
  | n + 1, i, hi, h => by
    rw [checkAll, Bool.and_eq_true] at h
    by_cases hin : i < n
    · exact checkAll_spec C n i hin h.1
    · rw [show i = n by omega]; exact h.2

theorem checkNode_edge (C : TagTrapCert) (hAll : C.checkAll 1570 = true)
    {i : Nat} (hi : i < 1570) (x : Bool) :
    let j := C.nodeNext i x
    j < 1570 ∧
    C.nodeMask j = step16 (C.nodePar i) x (C.nodeMask i) ∧
    C.nodePar j = !(C.nodePar i) ∧
    (if C.nodePar i then
       if C.nodeMask j % 2 == 1 then (C.nodeC i = 2 ∨ C.nodeC i = 4) ∧ C.nodeC j = 0
       else C.nodeC i < 4 ∧ C.nodeC j = C.nodeC i + 1
     else C.nodeC j = C.nodeC i) ∧
    tagClosed (C.nodeTag i) (C.nodeTag j) (C.nodePar i) (C.nodeC i) (C.nodeMask j % 2 == 1) = true := by
  have hc := checkAll_spec C 1570 i hi hAll
  unfold checkNode at hc
  simp only [Bool.and_eq_true] at hc
  have hedge : C.checkEdge (C.nodeMask i) (C.nodePar i) (C.nodeC i) (C.nodeTag i) x (C.nodeNext i x) = true := by
    cases x
    · exact hc.1.2
    · exact hc.2
  unfold checkEdge at hedge
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hedge
  obtain ⟨⟨⟨⟨hj, hm⟩, hp⟩, hgap⟩, htag⟩ := hedge
  refine ⟨hj, hm, hp, ?_, htag⟩
  cases hpi : C.nodePar i
  · rw [hpi] at hgap; simpa using hgap
  · rw [hpi] at hgap
    simp only [ite_true] at hgap ⊢
    cases hb : (C.nodeMask (C.nodeNext i x) % 2 == 1)
    · have hne : C.nodeMask (C.nodeNext i x) % 2 ≠ 1 := fun h => by
        rw [beq_iff_eq.mpr h] at hb; exact Bool.noConfusion hb
      simp only [hne, ite_false, Bool.false_eq_true, Bool.and_eq_true, decide_eq_true_eq,
        beq_iff_eq] at hgap ⊢
      exact hgap
    · have heq : C.nodeMask (C.nodeNext i x) % 2 = 1 := beq_iff_eq.mp hb
      simp only [heq, ite_true, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at hgap ⊢
      exact hgap

end TagTrapCert

def trapCert311 : TagTrapCert :=
  { stateP := 0xd8ffe8d5ffc651ffb9b7ffabd2ff8ed4ff5c52ff1ab9ff0cd3fed3b5fec620fea7b4fe9cb2fe8e90fe67b6fe3ad9fe2c55fe2cf8fde814fde8b8fd7821fd3951fcf1f7fcabf2fc8e23fc73d6fc6a90fc67d9fc2cd8fbe8f5fbc691fbb997fb4bd7fb2b53fb2b51faf1b5fae6b3fad391fab958faa854faa8b0faa7b2fa8ef4fa5c53f9d399f9ac53f9abd0f9a792f98e28f978d4f95cf7f92bd3f8d395f8c6f9f8acd7f8abf6f86ad0f867d4f85cd5f7c697f7abf8f7a890f7a7d2f78ed6f76a52f71ad3f6d3b5f6c691f6b920f6a7b4f69cb0f66714f65cb6f63ad8f5e854f5e850f597b8f578d6f56ad5f546b1f539f7f52b51f4f1d3f4d3d1f4b9d9f4ac10f4a7f2f48eb3f47356f46a94f45cf9f42c92f3ce55f3c6d1f3b920f367d7f32b51f2f1b5f2e611f2b958f2a890f2a7d2f28e96f26ad4f25cd9f22c53f1d399f1ac53f1ab50f197d6f16ad4f15cd5f146d7f12bd3f0d395f0c691f0b9f9f0acd7f0ab12f08ed0f067f4f05cf9f02cd8efe851efb9d2ef8ed5ef46d7ef2bb9ef0cd3eed395eec6d1eeb9d9eeacb4ee9cf0ee6754ee5cd9ee2c55ee2cd8ede8b3edd350ed97d2ed8ef6ed6a51ecf1d1ecb9f7ecab23ec7390ec67d9ec2cf5ebc621ebb9b7eb4b53eb2bb5eae6b3ead3b1eab955eaacd8eaa8b0eaa7b2ea8ef4ea5c52ea1ad8e9e854e9e8b8e978d6e96af7e92bf9e8acf6e86af4e85cd9e82cd3e7d3d5e7c697e7abf8e7a8d2e78ef6e76a53e6d391e6b9d9e6ac57e6ab20e6a794e69cb2e68eb4e65c54e5e822e5ceb8e578b1e539f7e52bd3e4d3d1e4b950e4a792e48ed6e46a94e45cd9e42c92e3ced5e3c6d6e36ab0e367b7e34b53e32b11e2f113e2d391e2b955e2ac90e2a7d2e28ed4e25cd8e1e853e1d3b9e1ac50e197d6e16ad4e15c91e13995e0c6d7e0ab98e0a8d6e06ad0e067f9e02cf8dfe8d5dfc6b7dfab90df6799df0cd3ded351deb9d9deac54dea890dea7b2de8ed4de5cb6de3ad9de2c55de2c52de1ad8dde814dde893ddd3b9ddacd0dda7d6dd6af5dcc6f7dcabf2dc8e93dc73d6dc6a90dc67d8dbe8f5dbc6d6db6ab7db4b97db2b53db2bf3dad3b1dab9d9daac54daa8b0daa7b2da8ef4da5c26da3a54d9e813d9d3d8d9a8d0d9a7d2d98eb8d978d4d95cf5d8c6d1d8b9d7d8ab92d88ef6d86af8d7a8d2d78ed6d76a52d71ad7d6abb4d69cf0d667d8d5e8b2d5ce50d597d5d546d7d52bb9d50c51d4f1d1d4b9d9d4ac10d4a7b3d473b4d45cd9d42c55d42cd5d3c6f1d3b920d36713d32bb5d2e693d2d3b1d2b955d2acd8d2a8d2d28eb6d26ad4d25c53d1ab50d197d6d16ad3d0d391d0b952d08ed6d06a94d05cf9d02cf8cfe893cfd351cfb9d2cf8ed5cf46d3ced3d1ceb9d9ceac10cea7b4ce9cd0ce6754ce5cd8cde8b2cdce99cdacd8cda8d0cda750cd97d2cd8ef6cd6ad4cd5cd7cd2bb9cd0c51ccf1d5ccc6d1ccb9d7ccab23cc73d9cc2cf5cbc6b1cbb9b7cb4b53cb2b25cae6f3cad3b1cab959caac55caac58caa8b0caa7f2ca8ef4ca5c96ca3a52ca1ad8c9e854c9e853c9abf7c92bf9c8acb8c8a8f6c86af4c85cd9c82cf3c7d3d5c7c6b7c7ab51c6b9d9c6ac55c6acd7c6abb0c6a7b4c69c22c68e20c667f4c65cb6c63a52c61ad8c5e822c5ce50c597b8c578d6c56ab1c539d7c52bb9c50c92c48eb3c473f9c42c15c42cd5c3c691c3b9d6c36ab7c34bd5c34653c32b51c2f1f3c2d3b1c2b9d9c2acd8c2a854c2a8d0c2a752c28e96c26ad4c25c53c1d3b9c1acd8c1a8d2c18ed4c15cd5c14691c139d3c0d395c0c6d1c0b9d7c0abb8c0a852c08ed6c06ad0c06794c05c93bfd3d5bfc651bfb9b7bfabd2bf8ed4bf5c52bf1ad3bed3b5bec6d7beab20bea7b4be9c32be8e90be67b6be3af8bde8b2bdceb8bd7821bd39d7bd2bb9bd0c51bcf1f2bc8e23bc7356bc6ad9bc2c55bc2cd8bbe8f5bbc691bbb9d7bb2b53bb2b51baf1b5bae6b3bad3b1bab958baa854baa8b0baa7d2ba8e54ba5c53b9d399b9ac53b9abd0b9a792b98ed4b95cf7b92bd3b8d395b8c6f9b8acd7b8ab98b8a8d6b86ad0b867d4b85cd5b7c697b7ab90b7a7d2b78e52b71ad3b6d3b5b6c6d1b6b9b0b6a7b4b69cb0b667d4b65cb6b63a12b61ad8b5e854b5e850b597b8b578d6b56ab1b539d7b52b51b4f1f2b48eb3b47356b46af9b42c92b3ced1b3b9d5b346d7b32b51b2f1b5b2e6d3b2d3d9b2ac58b2a850b2a796b26a54b25cd9b22c53b1d399b1ac53b1abd8b1a8d2b18e96b16ad4b15cd5b146d7b12bd3b0d395b0c6d1b0b9f9b0acd7b0ab12b08ed0b067f4b05cf8afe8d5af46d7af2bb9af0c93aed3d1aeb9d9aeac54ae5cd9ae2c55ae2cb3add3b9adacd0ada7d2ad8ef6ad6af5acc6d1acb9f7acab90ac67f5abc6b7ab4b53ab2bf3aad3b1aab9d9aaac55aaacb0aaa7b2aa8ef4aa5cb6aa3a52aa1ad8a9e854a9e8b8a978d6a96ad7a92b22a88ef6a86ad9a82cd3a7d3f8a7a8d2a78ef6a76a52a71a91a6b957a6abb4a69c90a667d8a5e822a5ce50a597f7a52b51a4f1d3a4d3d1a4b950a4a7b3a473b4a45cd9a42c55a3c6f1a3b9b0a367b7a34b53a32bb5a2e613a2d355a2ac90a2a7d2a28e96a26ad4a25cd8a1e850a197d6a16a91a139d3a0d398a0a852a08ed6a06a94a05cf9a02cf89fe8d59fc6979fab909f67999f0cd39ed3d19eb9599eac549ea8909ea7129e8ed49e5cb69e3ad99e2c559e2c529e1ad89de8939dd3b99dacd09da7d69d6a219d39f59cc6f79cabd29c8e939c73569c6a909c67d89be8f59bc6d69b6ab79b4bd59b46d79b2b539b2b519af1f39ad3b19ab9d99aac549aa8b09aa7b29a8ef49a5c269a3a5499e85399d3d899a8d099a7d2998eb8997896996ad4995cf598c6d198b992988ef6986ad09867f397d31197b9f897a89097a7d2978ed6976ad4975c9596c65796abb4969cd09667f895e8b295ce509597d6956ad59546d7952bb9950c5194f1d194b9d994acb39473b4945cd9942c55942cd593c6f193b9209367b7934b13932bb592e6b192b95592acd2928eb6926ad4925c5391ab509197d6916ad7912bd390d39190b9f990ac9890a852908ed6906a94905cf9902cf88fe8938fd3518fb9d28f8ed58f46b98f0c938ed3d18eb9548ea8108ea7f08e67548e5c558e2cd88de8b38dd3b28dce998dacd88da8d08da7508d97968d6ad48d5cd78d2bb98d0cd58cc6d18cb9f78cab238c73f58bc6918bb9b78b4b538b2b258ae6f38ad3b18ab9598aac558aacd88aa8b08aa7f28a8ef48a5cb68a3a528a1ad889e85489e85389ab988978f7892bf988acb888a892888ef6886af4885cd9882cf387d3d587c6b787abf887a8f6876a52871ad186b95586ac5786abb086a724869c22868eb08667f4865cb6863a52861ad885e82285ce508597b88578d6856ab18539d7852bb9850cd184b95084a792848eb38473f9842c9183b9d6836ab08367b7834bd583465182f1b582e6f382d32182b9d982ac5582acd882a85482a85082a7b6826ad4825c5381d3b981ac5381abd881a8508197d2818ed4815cd58146d380d3d180b9d780abb880a852808ed6806ad0806794805cf9802cf87fe8517fb9d27f8ed47f5c527f1ab97f0cb57ec6547ea8b47e9c907e67d97e2c557e2cf87de8b97dacd07da7517cf1f57cc6f77cab237c73907c67d97c2cf57bc6917bb9977b4b537b2bb57ae6f37ad3b17ab9597aac587aa8b07aa7b27a8ef47a5c267a3a5479e85379abb87978f7792bd378d3f978acb2788ef6786ad4785cd577c69777abf877a8d2778ed6776a52771ad376d39176b92076a724769c90766714765cb6763ad875e85475e8507597b87578d57546b17539f7752b5174f1d374d3d174b9d974ac1074a7f2748eb3747356746a94745cd9742c9273ce5573c6d173b9207367d7732b5172f1b572e61172b99072a7d2728ed4725cd9722c5371d39971ac507197d6716ad4715cd370d39570c6d770ab52708ed0706794705cf9702cd86fe8936fd3516fb9d26f8ed76f2bb96f0c956ec6b46e9cf06e67d96e2c556e2cd86de8236dd3b26dce506d97d76d2bb96d0c516cf1f76cab236c73906c67d96c2cf56bc6216bb9b76b4b536b2bb56ae6b36ad3b16ab9d86aa8b06aa7f26a8ef46a5c5469e8286978f7692bf968acb868a8f6686af4685cd567c69767abf867a8d2678ef6676a5366d3d166b9d966ac5566acb066a7b2668ef4665c52661a5465e8b86578d6656ab16539f7652bd364d3d164b95064a792648ed6646a94645c9263ce5563c6d6636ab06367d563461162f1d362d3d962acd062a7d2628ed4625cd861e85361d3b961acd861a8506197d2618ed6616ad4615c9560c6d160b9d760abd06067f9602cd55fc6b75fab905f67d35ed3515eb9d95eacb05ea7b25e8ed45e5cb65e3a525e1ad85de8145de8d65d6a215d39f25c8e935c73d65c6ad85be8d65b6ad75b2b515af1d35ad3d95aac545aa8105aa75359d3d859a8d059a7d2598ed4595cf558c6d158b9d758abd058671157b99057a7d2578e52571ab556c6d756abb4569cf05667d855e8b255ce505597d6556ad7552bb9550c5154f1b35473d9542c55542cd553c6f153b913532bb552e69352d3b152b9d852a8d2528eb6526ad4525c5351abd7512bd350d39150b9f950ac12508ed6506af84fe8d54f46b94f0cd34ed3d14eb9d94eac104ea7544e5c554e2c934dd3994dacd84da8d04da7d24d8ef64d6ad44d5cd54cc6d14cb9f74cabf54bc6274b4bf34ad3b14ab9594aac554aac904aa7b24a8ef44a5c964a3a524a1ad849e85449e8b84978d7492bf6486ad9482cf347d3f847a8f6476a9146b9d746abb4469c204667d845e82245ce504597d7452bb9450cd144b95044a7b3447394445cf9442c15442cd543c69143b9b04367b7434b53432bb342d3b142b95542acd842a89042a752428e96426ad4425c104197d54146914139d340d3b840a852408ed6406a94405cf9402c933fd3d53fc6513fb9b73fabd23f8ed43f5cd33ed3953ec6d73eab203ea7323e8e903e67b63e3af83de8b23dceb83d78213d39d73d2bb93d0cf23c8e233c73563c6a553c2cd83be8f53bc6d73b2b533b2b513af1953ae6b33ad3b13ab9583aa8543aa8b03aa7d23a8e543a5c5339d39939acd039a792398ed4395cf7392bd338d39538c6f938acd738ab9838a8d6386ad03867d4385cd537c69037a7d2378e52371ad336d3b536c6d136b9b036a7b4369c92368eb03667d4365c12361ad835e85435e8503597b83578d6356ab13539d7352b5134f1b33473d6346af9342c9233ced133b9d53346d7332b5132f1b532e6d332d3d932ac5832a85032a796326a54325cd9322c9931ac5331abd831a8d2318e96316ad53146d7312bd330d3d130b9f930acd730ab12308ed03067f4305cf82fe8d52f46d72f2bb92f0c932ed3d12eb9d92eac542e5cd92e2c552e2c932dd3b92dacd02da7d22d8ef62d6af52cc6d12cb9f72cab902c67f52bc6272b4b532b2bf32ad3b12ab9d92aac552aacb02aa7b22a8ef42a5cb62a3a522a1ad829e85429e8b82978d6296ad7292b22288ef6286ad9282cd327d3f827a8d2278ef6276a52271a9126b95726abb4269c902667d825e82225ce502597f7252b5124f1d324d3d124b95024a7b32473b4245cd9242c5523c6f123b9b02367b7234b53232bb522e61322d35522ac9022a7d2228e96226ad4225cd821e8502197d6216a912139d320d39820a852208ed6206a94205cf9202cf81fe8d51fc6971fab901f67991f0cd31ed3911eb9591eac541ea8121e8eb61e3ad91e2c551e2c521e1ad81de8931dd3b91dacd01da7211d39f51cc6f71cabd21c8e931c73561c6a901c67d81be8f51bc6d61b6ab71b4bd51b46d71b2b531b2b511af1f31ad3b11ab9d91aac541aa8b01aa7b21a8ef41a5c261a3a5419e85319d3d819a8d019a792198eb8197896196ad4195cf518c6d118b992188ef6186ad01867f317d31117b9f817a89017a7d2178ed6176ad4175c52171a9516c65716abb4169cd01667f815e8b215ce501597d6156ad51546d7152bb9150c5114f1d114b9d914acb31473b4145cd9142c55142c5513c6f113b9201367b7134bb512e63112b95512acd2128eb6126ad4125c5311ab501197d6116ad7112bd310d39110b9f910ac9810a852108ed6106a94105cf9102cf80fe8930fd3510fb9d20f8ed50f46b90f0c930ed3d10eb9540ea8100ea7f00e67540e5c550e2cd80de8b30dd3b20dced80da8d00da7500d97960d6ad40d5cd70d2bb90d0cd50cc6d10cb9f70cab230c73f50bc6910bb9b70b4b530b2b250ae6b30ad3b10ab9590aac550aacd80aa8b00aa7f20a8ef40a5cb60a3a520a1ad809e85409e85309ab980978f7092bf908acb808a892088ef6086af4085cd9082cf307d3d507c6b707abf807a8f6076a52071ad106b95506acd706abb006a724069c22068e900667f4065cb6063a52061a2205ceb80578d6056ab10539d7052bb9050cd104b95004a792048ef9042c15042c9103b9d6036ab00367b7034bd503465102f1b502e6f302d32102b9d902ac5502ac5402a85002a7b6026ad4025c5301d3b901ac5301abd801a8500197d2018ed4015cd50146d300d3d100b9d700abb800a852008ed6006ad00067f9002c52971a,
    nextP  := 0x200401803008010028050100200480901c0380600c0220440901202e05c0c8190300600f81f0380700e81d03a07410821040080128250540a81a83506e0dc1d03a0600c0190320680d01702e0760ec1e83d07c0f82104208a1142204408c118238470901202484909a1342604c09c1382784f0a8150320640cc198338670d01a0348690d41a83586b0de1bc2d85b0b81702f05e0be17c2b0560ae15c2c0580e41c83a0740ea1d43b0760ee1dc3c0780f61ec3e07c0fa1f43f07e10020040881108210428851042084388710c2184608c11a2344708e1202404909212624c4c0981322644d89b1382704f09e13e27c4a89512c2584b8971282505f8bf17c2f8600c018630c638c7190320658cb198330670ce19e33c680d01a634c6a0d41a4348570ae1602c0588b116a2d45b8b71702e05d0ba1782f0528a514c298540a81522a4550aa1562ac518a3148290500a01ac3586c8d91b636c6e8dd1be37c6f0de1c0380708e11c4388718e31cc398750ea1d63ac748e91d23a4760ec1da3b4790f21e23c4798f31f63ec7e8fd1fc3f87c0f81f43e87b8f72024048110220a414831062124248510a21642c8610c21c4388790f220440899132224448f11e23a47491923248490931262344688a91522e45c8a1142b4568ae15c2ba574af95f2c2584b11622d05a0b49692d45a8b616c2da5b4b796f2dc5b8b99732ea5d4bb9772f25e4be97d2fc5f8c318630e61cc498931662cc1983308610c0180288510a194328c518a3947292524a594b29a534a714e2a0540a91522a654caa9552b25649a93526c4d89c13827a4f49f13e27e4fca09412604c0991322684d09512a2584b094128318630c718e320640c9192328650ca99532e65ccc198334668cd99b338670d09a133c678cf99f33e67cce99d34668cd11a2348690d31a634e69cd49a93626c4d91b23666ccd71ae35e6bcd81b03686d0da9b536c6d8db9b73726e4dc1b83786f0de9bd37c6f8df9bf382704e11c2388710e19c339e73ce81d03a4748e99d33a8750ea9d53ac758e49c9394728e61cc39c738e29c53b4768ee1dc3ba774ef1de3c4788f29e53ce79cf51ea3d67acf61ec3de7bcf91f23e07c0fb9f73f07e0fc9f93f47e8fa1f43ec7d8f99f33e67cd0620c41c83907a0f4228450a21442a8550b21642e85d0c2184348690e21c43a87502a0541082104a093fe7fd0020040680cfe1fc3fc7f8fd9fb4ec9d93ba774f29e53e27c4fc9f941a83508a1142a8550ca1943a87516a2d4628c51ca3948a91526a4d4a29452aa554ba9752ca594c298534a694f29e538a71532a654ea9d542a8552aa5512a2542a8556aad55cab9592b2568ad15aab556cad95bab7570ae15c2b8574ae95dabb578af160ac157eafd5f2be598b3165acb59eb3d6b2d6590b2164ac958ab15632c6586b0d2724e49e93d282504ac9592ba574ae95d2c2584b29652da5b4b49692f25e4be97d2ea5d4b8971302604c4989322644ca995332664d09a13526a4ce99d3a2744dc9b936a6d4da9b51ba374708e11e23c47e8fd1f23e48090120a4148490921a434889112324648a91523a474909212624c49a93515a2b45a8b51722e45e8bd18a314668cd1aa3544688d1222444a89513a274508a114a2944088110a214448896c2d85b4b696dadb5b8b716fadf5c0b8172ae55d0ba174ae95d8bb177aef5e2bc5782f05eebdd7a2f45f0be17caf95fabf581b03608c118130261ec3d8a314614c298630c610c218430862ac558bb17630c618fb1f63cc7990320642c8591322646c8d93b2764cc9994328652ca59732e67ecfda0b41684d09a1b43688d11a3346694d299ab3566ccd99c338672ce59d33a660cc198b31664cc9a6b4d69ed3da8b516a4d49ab3566aed5dac3586b2d65adb5b6b8d71b03606c2d85af35e6bad75b1b636c4d89b43686d2da5b536a6dcdb9b7b6f000001bd37a6e2dc5b93726e0dc1cd39a736e6dcfb9f746e8dd23a474ee9dd43a8754ea9d63ac75aeb5d8bb1764ec9d83b0712e25c5b8b718e31c6b8d71ee3dc9392726e4dcab9572ee5dc0380702e05c1b83708e11c2b8570ce19bf37e6fedfdda3b4776eeddebbd778ef1df3be780f01e0bc1792f25e3bc778ef1de5bcb79af35e73ce79ef3de8bd17b4f69edbdb7b8f71ec3d87bef7df1be37c8f91f43e87d2fa5f53ea7d4fa9f6bed7dcfb9f8bf17e0fc1f7bef7f8ff1fdbfb80300601402809011fd3fa7e6fcdf93f287b0f62144288911222c4589312626c4d8a114229c538af15e2dc5b8bb1762fc5f8cb1963746e8df1be384708e51ca34c698d91b233c67849092134268530a615c2b85b0b6184308630c61a43486b0d61bc378770ee1e43c82d05a0f41e83f07e1142281f03e0a41482b0560440881702e03406a89512a3546a8f51ea554aa9b536a8d51aa554aa9d53aa9552aad55aad55aae55cab3566ad55aab556aac558abd57aafd5fac558ab1d63acb596b4568ae55caba574aef5deb656cadd5bab8570af15e2bd57aaf95f2bf57eafb5f6c0580aff5fec0d81b0560ac1d83b09612c3586b0f61ec4588b1b636c5d8bb33666cdd9bb3d67acfd9fb43686d15a2b4768ed25a4b29652cad95b2f65ec8d91b2564ad4da9b576aed6dadb5d6bad85b0b636c6d95b2b776eedf5beb81702e25c4b8f71ee55caba1742e8dd1ba9752ec5d8bad75af0de1bc778ef25e4bb9772efddfbb776eedddbc118230560ac1b8370760ec1f83f09e13c2b8570be17c338670f61ec41882fd5fabff7ff00e01c0b816f85f0be57caf9df3beb7d6fb5f6bd77aef6dedbd37a6724e49cb39673ce79d33a6754ea9d73ae76ced9df3be78cf19e53ca7bcf79f13e27b4f69f53ea7dcfb9f93f27ecfd9fd3fa7fcffa0140281502a0740e83506a0941285d0ba1943286d0da114228750ea1f43e8a514a334668d51aa3746e8e51ca3b4768ed1da3f47e90520a4348693526a4949291522a6d4da9ad35a774ee9fd3fa8750e97d2fa614c298d31a594b296d2da514a2584b09632c6594b29672ce5a4b496b2d65dcbb9792f25ecbd981302614c298330662cc598d31a624c498730e63cc7991322664cc99b336674ce9ad35a6bcd79a534a704e09c3386714e29b536a6ccd99312624d49a93726e4ec9d93927250ca194528a51ca394b29653ca794f29e554aa9532a655cab9592b256cad90b2164448891322645c8b91d23a46c8d9212424949290120240c8190520a41c839092123d47a8f71ee3e47c8ed1d800ad7008b6c042df012b80072e5018b8c092e902abb40caf103ebdc0eaf503abd410af8046bec122fc06ac3c1b31006ec441830a068c381730807ac5c1f318084c702231e08ec8424322092c8c2532409ac9c2732809eca42a32e0a4cb031b3e0ced08353450ded282db350bcce030b3c0accc02c3320e4d343a34f0ead403bb520f0d4c3db560f8d5c3f359100d6c40b5c108d8042b61104d7843b6310cd884636811ada44836c124db849b6f1300004cb74136dd84e37713cde44fb7a12adc44b37212edcc4a37017ee685f399180e6c61b9e18ee8c643a4196e9c663a919eeb4683ae1a8ec8693b015ce245838b16ae405bb92170e4c52b8014ce0455385156e1851b7e148dfc5037b1aced06bbb51b2edc6dbb91beef46f3bc1c2efc733c41d4f2074bc71d2f1c763ca1daf2c773cc1e4f407b3d41e8f487dbd91fcf707c3d61f4f607bbd5202f7c813e020af8c833e4212f9c853e8216fa4873ec21efb4883ee226fc48ebfb24700493404234fe08dbf922afcc8bbf52b90fcaec402bf108b0c442c5114b444c2d3134b544e2d5138b6c512dd148b9c582e3154bac5a2f3180bd4612fb190bf46530d1bcc3c703131c8c5c743071acc246c289094a1c2428d0a0a3c292910a8a6c2f29d0c4a94342a70d4aac372b30f09ac1626d05c9c41927506c9ec1e2770709f41f27f08098410263044994122590289440631d1dcc84793251f8cac8532f21ccc488337230ce48d343250cf49133b23cd1c96345254d4c9a35727cd9cae35d298d7ca83692bcdb4b43732dcdd4b83792e8df4bc37f2f8e0cc03a1360e94dc3a7374ea4de3ad37ce4cd0395344e64d438d328ecce73b73a0ee4e93bd3b0f04ee3c53c0f2cf43cf3dcf54fa3d73f0f65003dd408f95063e1410fbd0a3e9420f9d073e741d0652941d4ad08d324294dd0ad3842d4e50c53c4354f90e54143b50902d1e41749cffd1340145500d16407460fe5104ed6a13f5b44ff6d541dba5096f142dbd50d6fd465c551570d47dc85277314a5cd52b7394b5cf5317454d5d354f789545e355379556dea5657c55b5f756f7e15c5f95717e55ddfc5797f560e0457f8095f60059984965e115a38696b62158b82d61e0749d5e528d7b4a55f12b5834b16152dd894bd6313058e4c5641325934d566133d964e569539da64dd67537da04db67136d9c46f5811c56147b5991fd674815a52156a4875ad2256d48d5bd23d704915c52657549b5d91855746756d1ad5d44752d1454e45353d105484455250fd458ea6363b98e8f063e3c9908fa6463f99390a656431969146664619b91a672499a092267a4b1a392e6964c9a893e6ae501ac93c6aa571b394c6ba541af9486b6579b49626d65b9b996c6e25c1ba9726ee5d1bc9766f65f9c097c6fe601c198270a631c49b07426d9d19ba74e6f1d49be75a719d799e722681c99a672e6a1cc9aa736649c599471a659c79cc762741db9d2772761de9da77e771e09de786791e39e8796799e49ee79e7c1e89ea79a7d1ea9f27a6801eca027b6811eea0a7c6831f2a147de841f4a127d6839f3a5483695a0ea5c84299a12a6884e9ba14a708569d217a788629ea19a82872a121da8086e8ea04a3c8168fa06a4281e91a09a4a82a93a0ba267fe8aa00a2c8068ba02a3080e889fda247faa221ea98892a822aa9a89aa8a2baa48b2a9a2dab88d2ad232ab48caafa36ac48e6b1a3aac88eeb2a3cae4926b9a4aae892eb8247af493ebf253afe952c1255b0695ac2257b0895ec3a59b1096ac6a5fb16976c525cb349b2cca6bb449c2d1a71b4e9d6cba69b2298ec7a61bd0ab2f62afbdcac2f7ab1be8acefc2b7bf6ae6ff2bdc06b03032c2c12b13062c7c20b2b0dad2c38b4f0ead4c3eb570b2cec30b430a2cdb92a42e5a92ba4a66eaa9bbaea76eca9fbb4a82eeaa3bbca92f02a5bccaaaf3aabb72a0ae0a88b84a26e328db669f6dba80b70a06d627ab5e9eed5278768359db0d8770369dd0dc778379df0e0780389e08e3784391e18e578c3a1e38e978e3a5e28e77943b1e58ed79a3bde70f07a63d5ed0fc7b83f9ee8ff7ac3e1eb8f97b03e9ef1007be405f09037c6415f11047ca41df21067cc421f410a7d242df510c7d6435f690f7dc441f89137e0449fd91d7fa47dff1207fe4860012280248e01124806495fb1187ee465fd11c7e6455fa11680a49e039298124ae0512c8184b60692e81c4be099338304de0d13983a4f21094084650a1294484e516141468545221714c85852a1c15687255e1d1588665461b15486453e1914f8b85da2f1788c45ee3197c8cc5fe341818d460a369858e26223998a89e5ae2a1708ac5ca2c97488c58e239648905962516689659e2095e8865821f15b6961c1a607169c1cda90776a81e5aa87a6ae1f1ac87e6b41fdad8806c0211b08856be20db18876c8221b28896cc229b388b6d0231b508e6d623db78936da245ba89a6ec26dbc09d6e2255be0a16fa289c10a770e2b1c40ad7122b9c50af7162c1c58b071a2c9c70b371e2d1cb0bb7282e5c88b674c329d28c9756335d78d1766355d00c4742315d10c6738305ce8c27302f58b03c62e0f58c83f6341018d84163a10d918496481299284b6501399505065213d9685365c15196052656145978556661659a05a6761819e86266e175a386c6901b5a486e680195a00655f40897f0265fe09d808296000a18282b60c0b18382d6120bd858316160c58683361c0d1890386260e5740115d404d758145dc0597901a5e00617981b5ec0797080a5c402d7200d5cc03d738105ba0196f0075b200adb5b6 }

theorem checkAll311_ok : trapCert311.checkAll 1570 = true := by decide +kernel
theorem start311_mask  : trapCert311.nodeMask 0 = 38682 := by decide +kernel
theorem start311_par   : trapCert311.nodePar 0 = false := by decide +kernel
theorem start311_c     : trapCert311.nodeC 0 = 1 := by decide +kernel
theorem start311_tag0  : hasTag (trapCert311.nodeTag 0) 0 = true := by decide +kernel

def idxSeq : Nat → Nat
  | 0 => 0
  | n + 1 => trapCert311.nodeNext (idxSeq n) (drv altCol empty (311 + n) 17)

theorem idxSeq_inv : ∀ n : Nat,
    idxSeq n < 1570 ∧
    trapCert311.nodeMask (idxSeq n) = mask16 (311 + n) ∧
    trapCert311.nodePar (idxSeq n) = altCol (311 + n)
  | 0 => by
    refine ⟨by decide, ?_, ?_⟩
    · rw [idxSeq, start311_mask, Nat.add_zero, rowNat_311_mask]
    · rw [idxSeq, start311_par, Nat.add_zero]; decide
  | n + 1 => by
    obtain ⟨hi, hm, hp⟩ := idxSeq_inv n
    obtain ⟨hj, hjm, hjp, _, _⟩ :=
      trapCert311.checkNode_edge checkAll311_ok hi (drv altCol empty (311 + n) 17)
    refine ⟨hj, ?_, ?_⟩
    · show trapCert311.nodeMask (trapCert311.nodeNext (idxSeq n) (drv altCol empty (311 + n) 17)) =
        mask16 (311 + (n + 1))
      rw [hjm, hp, hm, mask16_succ, show 311 + n + 1 = 311 + (n + 1) by omega]
    · show trapCert311.nodePar (trapCert311.nodeNext (idxSeq n) (drv altCol empty (311 + n) 17)) =
        altCol (311 + (n + 1))
      rw [hjp, hp, show 311 + (n + 1) = (311 + n) + 1 by omega, altCol_succ]

theorem idxSeq_even_bit (k : Nat) :
    (trapCert311.nodeMask (idxSeq (2 * k)) % 2 == 1) = u empty (155 + k) := by
  rw [(idxSeq_inv (2 * k)).2.1, show 311 + 2 * k = 2 * (155 + k) + 1 by omega]
  have h0 : (mask16 (2 * (155 + k) + 1)).testBit 0 = u empty (155 + k) :=
    testBit_mask16 (2 * (155 + k) + 1) 0 (by decide)
  rw [Nat.testBit_zero] at h0
  rcases Nat.mod_two_eq_zero_or_one (mask16 (2 * (155 + k) + 1)) with hmod | hmod
  · rw [hmod] at h0 ⊢; exact h0
  · rw [hmod] at h0 ⊢; exact h0

def cAt (k : Nat) : Nat := trapCert311.nodeC (idxSeq (2 * k))
def tagMaskAt (k : Nat) : Nat := trapCert311.nodeTag (idxSeq (2 * k))

theorem cAt_step_full (k : Nat) :
    TagTrapCert.preserve4 (tagMaskAt k) (trapCert311.nodeTag (idxSeq (2 * k + 1))) = true ∧
    ((u empty (155 + k + 1) = true →
      (cAt k = 2 ∨ cAt k = 4) ∧ cAt (k + 1) = 0 ∧
      TagTrapCert.tagClosed (trapCert311.nodeTag (idxSeq (2 * k + 1))) (tagMaskAt (k + 1)) true (cAt k) true = true) ∧
     (u empty (155 + k + 1) = false →
      cAt k < 4 ∧ cAt (k + 1) = cAt k + 1 ∧
      TagTrapCert.preserve4 (trapCert311.nodeTag (idxSeq (2 * k + 1))) (tagMaskAt (k + 1)) = true)) := by
  have hi0 := (idxSeq_inv (2 * k)).1
  have hp0 := (idxSeq_inv (2 * k)).2.2
  have he0 : altCol (311 + 2 * k) = false := by
    unfold altCol; rw [show (311 + 2 * k) % 2 = 1 by omega]; rfl
  have hedge0 := trapCert311.checkNode_edge checkAll311_ok hi0 (drv altCol empty (311 + 2 * k) 17)
  have hc1 : trapCert311.nodeC (idxSeq (2 * k + 1)) = cAt k := by
    have := hedge0.2.2.2.1; rw [hp0, he0] at this; exact this
  have htag01 : TagTrapCert.preserve4 (tagMaskAt k) (trapCert311.nodeTag (idxSeq (2 * k + 1))) = true := by
    have := hedge0.2.2.2.2
    rw [hp0, he0] at this
    unfold TagTrapCert.tagClosed at this
    simp only [Bool.not_false, Bool.true_or, ite_true] at this
    exact this
  have hi1 := (idxSeq_inv (2 * k + 1)).1
  have hp1 := (idxSeq_inv (2 * k + 1)).2.2
  have he1 : altCol (311 + (2 * k + 1)) = true := by
    unfold altCol; rw [show (311 + (2 * k + 1)) % 2 = 0 by omega]; rfl
  have hedge1 := trapCert311.checkNode_edge checkAll311_ok hi1 (drv altCol empty (311 + (2 * k + 1)) 17)
  have hgap1 := hedge1.2.2.2.1
  have htag1 := hedge1.2.2.2.2
  rw [hp1, he1] at hgap1 htag1
  simp only [ite_true] at hgap1
  have hnxt : trapCert311.nodeNext (idxSeq (2 * k + 1)) (drv altCol empty (311 + (2 * k + 1)) 17) =
      idxSeq (2 * (k + 1)) := by
    rw [show 2 * (k + 1) = (2 * k + 1) + 1 by omega]; rfl
  rw [hnxt, hc1] at hgap1 htag1
  have hbit : (trapCert311.nodeMask (idxSeq (2 * (k + 1))) % 2 == 1) = u empty (155 + k + 1) := by
    simpa [Nat.add_assoc] using idxSeq_even_bit (k + 1)
  rw [hbit] at hgap1 htag1
  refine ⟨htag01, ?_⟩
  cases hu : u empty (155 + k + 1)
  · rw [hu] at hgap1 htag1
    simp only [Bool.false_eq_true, ↓reduceIte] at hgap1
    simp only [TagTrapCert.tagClosed, Bool.not_true, Bool.not_false, Bool.false_or, ite_true] at htag1
    exact ⟨fun ht => absurd ht (by decide), fun _ => ⟨hgap1.1, hgap1.2, htag1⟩⟩
  · rw [hu] at hgap1 htag1
    simp only [↓reduceIte] at hgap1
    exact ⟨fun _ => ⟨hgap1.1, hgap1.2, htag1⟩, fun hf => absurd hf (by decide)⟩

def nextGapTag (prevTag c : Nat) : Nat :=
  if c == 2 then 1
  else match prevTag with
    | 1 => 2
    | 2 => 3
    | _ => 0

def histTag : Nat → Nat
  | 0 => 0
  | k + 1 => if u empty (155 + k + 1) then nextGapTag (histTag k) (cAt k) else histTag k

theorem histTag_inv : ∀ k : Nat, histTag k < 4 ∧ hasTag (tagMaskAt k) (histTag k) = true
  | 0 => ⟨by decide, start311_tag0⟩
  | k + 1 => by
    obtain ⟨hlt, htagk⟩ := histTag_inv k
    obtain ⟨hp01, hblack, hwhite⟩ := cAt_step_full k
    have htag1 : hasTag (trapCert311.nodeTag (idxSeq (2 * k + 1))) (histTag k) = true :=
      hasTag_of_preserve _ _ hp01 (histTag k) hlt htagk
    cases hu : u empty (155 + k + 1)
    · rw [histTag, hu]
      simp only [Bool.false_eq_true, ↓reduceIte]
      have hw := hwhite hu
      exact ⟨hlt, hasTag_of_preserve _ _ hw.2.2 (histTag k) hlt htag1⟩
    · rw [histTag, hu]
      simp only [↓reduceIte]
      obtain ⟨hc, _, htc⟩ := hblack hu
      unfold TagTrapCert.tagClosed at htc
      simp only [Bool.not_true, Bool.false_or, Bool.false_eq_true, ↓reduceIte] at htc
      rcases hc with hc2 | hc4
      · rw [hc2] at htc ⊢
        simp only [beq_self_eq_true, ↓reduceIte, Bool.and_eq_true, nextGapTag] at htc ⊢
        exact ⟨by decide, htc.2⟩
      · rw [hc4] at htc ⊢
        simp only [show (4 == 2) = false by decide, Bool.false_eq_true, ↓reduceIte,
          beq_self_eq_true, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', nextGapTag] at htc ⊢
        have h0123 : histTag k = 0 ∨ histTag k = 1 ∨ histTag k = 2 ∨ histTag k = 3 := by omega
        rcases h0123 with h0 | h1 | h2 | h3
        · rw [h0]; refine ⟨by decide, ?_⟩
          rcases htc.1.1.1 with hb | hy
          · rw [h0] at htag1; rw [htag1] at hb; cases hb
          · exact hy
        · rw [h1]; refine ⟨by decide, ?_⟩
          rcases htc.1.1.2 with hb | hy
          · rw [h1] at htag1; rw [htag1] at hb; cases hb
          · exact hy
        · rw [h2]; refine ⟨by decide, ?_⟩
          rcases htc.1.2 with hb | hy
          · rw [h2] at htag1; rw [htag1] at hb; cases hb
          · exact hy
        · rw [h3]; refine ⟨by decide, ?_⟩
          rcases htc.2 with hb | hy
          · rw [h3] at htag1; rw [htag1] at hb; cases hb
          · exact hy

/-- No black step of `cAt k = 2` (gap 3) may occur with `histTag k = 1` or `histTag k = 3`. -/
theorem gap3_forbids_tags_1_3 (k : Nat) (hu : u empty (155 + k + 1) = true) (hc : cAt k = 2) :
    histTag k ≠ 1 ∧ histTag k ≠ 3 := by
  obtain ⟨hlt, htagk⟩ := histTag_inv k
  obtain ⟨hp01, hblack, _⟩ := cAt_step_full k
  have htag1 : hasTag (trapCert311.nodeTag (idxSeq (2 * k + 1))) (histTag k) = true :=
    hasTag_of_preserve _ _ hp01 (histTag k) hlt htagk
  obtain ⟨_, _, htc⟩ := hblack hu
  unfold TagTrapCert.tagClosed at htc
  simp only [Bool.not_true, Bool.false_or, hc, beq_self_eq_true, Bool.false_eq_true, ↓reduceIte,
    Bool.and_eq_true] at htc
  constructor <;> intro heq <;> rw [heq] at htag1 <;> simp [htag1] at htc

theorem cAt_zero_of_black_ge157 (k : Nat) (hk : u empty (155 + k) = true) :
    k ≥ 2 ∧ cAt k = 0 := by
  cases k with
  | zero =>
    have h155 : u empty 155 = false := u_empty_154_157.2.2.2.2.1
    rw [Nat.add_zero, h155] at hk; cases hk
  | succ k1 =>
    cases k1 with
    | zero =>
      have h156 : u empty 156 = false := u_empty_154_157.2.2.2.2.2.1
      rw [show 155 + 1 = 156 by omega, h156] at hk; cases hk
    | succ k2 =>
      exact ⟨by omega, ((cAt_step_full (k2 + 1)).2.1 (by simpa [Nat.add_assoc] using hk)).2.1⟩

/-- Every black cell at `s >= 155` satisfies the exact `{3, 5}` gap law AND identifies `cAt`. -/
theorem u_empty_gaps_155 (k : Nat) (hblack : u empty (155 + k) = true) :
    (u empty (155 + k + 1) = false ∧ u empty (155 + k + 2) = false ∧ u empty (155 + k + 3) = true ∧
      cAt (k + 2) = 2 ∧ histTag (k + 3) = 1) ∨
    (u empty (155 + k + 1) = false ∧ u empty (155 + k + 2) = false ∧ u empty (155 + k + 3) = false ∧
      u empty (155 + k + 4) = false ∧ u empty (155 + k + 5) = true ∧
      cAt (k + 4) = 4 ∧ histTag (k + 5) = (match histTag k with | 1 => 2 | 2 => 3 | _ => 0)) := by
  obtain ⟨_, hc0⟩ := cAt_zero_of_black_ge157 k hblack
  have hu1 : u empty (155 + k + 1) = false := by
    cases hu : u empty (155 + k + 1)
    · rfl
    · have hc := ((cAt_step_full k).2.1 hu).1
      rw [hc0] at hc; rcases hc with h | h <;> cases h
  have hc1 : cAt (k + 1) = 1 := by
    rw [((cAt_step_full k).2.2 hu1).2.1, hc0]
  have ht1 : histTag (k + 1) = histTag k := by
    rw [histTag, hu1]; rfl
  have hu2 : u empty (155 + k + 2) = false := by
    cases hu : u empty (155 + k + 2)
    · rfl
    · have hc := ((cAt_step_full (k + 1)).2.1 (by simpa [Nat.add_assoc] using hu)).1
      rw [hc1] at hc; rcases hc with h | h <;> cases h
  have hc2 : cAt (k + 2) = 2 := by
    rw [((cAt_step_full (k + 1)).2.2 (by simpa [Nat.add_assoc] using hu2)).2.1, hc1]
  have ht2 : histTag (k + 2) = histTag k := by
    rw [histTag, show 155 + (k + 1) + 1 = 155 + k + 2 by omega, hu2]; exact ht1
  cases hu3 : u empty (155 + k + 3) with
  | true =>
    have ht3 : histTag (k + 3) = 1 := by
      rw [histTag, show 155 + (k + 2) + 1 = 155 + k + 3 by omega, hu3, hc2]
      simp [nextGapTag]
    exact Or.inl ⟨hu1, hu2, rfl, hc2, ht3⟩
  | false =>
    have hc3 : cAt (k + 3) = 3 := by
      rw [((cAt_step_full (k + 2)).2.2 (by simpa [Nat.add_assoc] using hu3)).2.1, hc2]
    have ht3 : histTag (k + 3) = histTag k := by
      rw [histTag, show 155 + (k + 2) + 1 = 155 + k + 3 by omega, hu3]; exact ht2
    have hu4 : u empty (155 + k + 4) = false := by
      cases hu : u empty (155 + k + 4)
      · rfl
      · have hc := ((cAt_step_full (k + 3)).2.1 (by simpa [Nat.add_assoc] using hu)).1
        rw [hc3] at hc; rcases hc with h | h <;> cases h
    have hc4 : cAt (k + 4) = 4 := by
      rw [((cAt_step_full (k + 3)).2.2 (by simpa [Nat.add_assoc] using hu4)).2.1, hc3]
    have ht4 : histTag (k + 4) = histTag k := by
      rw [histTag, show 155 + (k + 3) + 1 = 155 + k + 4 by omega, hu4]; exact ht3
    have hu5 : u empty (155 + k + 5) = true := by
      cases hu : u empty (155 + k + 5)
      · have hlt := ((cAt_step_full (k + 4)).2.2 (by simpa [Nat.add_assoc] using hu)).1
        rw [hc4] at hlt; exact absurd hlt (by decide)
      · rfl
    have ht5 : histTag (k + 5) = (match histTag k with | 1 => 2 | 2 => 3 | _ => 0) := by
      rw [histTag, show 155 + (k + 4) + 1 = 155 + k + 5 by omega, hu5, hc4, ht4]
      simp [nextGapTag]
    exact Or.inr ⟨hu1, hu2, rfl, hu4, hu5, hc4, ht5⟩

/-- **`no-33` for ALL `s >= 155`**: if `u empty s = true` and `u empty (s + 3) = true`,
then `u empty (s + 6) = false` (no two consecutive gap-3 blocks ever occur from `s >= 155`!). -/
theorem u_empty_no_33 (s : Nat) (hs : 155 ≤ s)
    (h0 : u empty s = true) (h3 : u empty (s + 3) = true) :
    u empty (s + 6) = false := by
  obtain ⟨k, rfl⟩ : ∃ k, s = 155 + k := ⟨s - 155, by omega⟩
  have ht3 : histTag (k + 3) = 1 := by
    rcases u_empty_gaps_155 k h0 with ⟨_, _, _, _, ht⟩ | ⟨_, _, hu3f, _⟩
    · exact ht
    · rw [show 155 + k + 3 = 155 + k + 3 from rfl, hu3f] at h3; cases h3
  cases h6t : u empty (155 + k + 6)
  · rfl
  · exfalso
    rcases u_empty_gaps_155 (k + 3) (by simpa [Nat.add_assoc] using h3) with
      ⟨_, _, _, hc5, _⟩ | ⟨_, _, h6f, _⟩
    · have hforb := gap3_forbids_tags_1_3 (k + 5) (by simpa [Nat.add_assoc] using h6t) hc5
      have htag5 : histTag (k + 5) = 1 := by
        rcases u_empty_gaps_155 (k + 3) (by simpa [Nat.add_assoc] using h3) with ⟨hu4, hu5, _, _, _⟩ | ⟨_, _, h6f, _⟩
        · have h34 : histTag (k + 4) = histTag (k + 3) := by
            rw [histTag, show 155 + (k + 3) + 1 = 155 + (k + 3) + 1 from rfl, hu4]; rfl
          have h45 : histTag (k + 5) = histTag (k + 4) := by
            rw [histTag, show 155 + (k + 4) + 1 = 155 + (k + 3) + 2 by omega, hu5]; rfl
          rw [h45, h34, ht3]
        · rw [show 155 + (k + 3) + 3 = 155 + k + 6 by omega] at h6f
          rw [h6f] at h6t; cases h6t
      exact hforb.1 htag5
    · rw [show 155 + (k + 3) + 3 = 155 + k + 6 by omega] at h6f
      rw [h6f] at h6t; cases h6t

/-- **`no-3553` for ALL `s >= 155`**: if gaps starting at `s` begin with `3-5-5`, the next gap cannot be `3`. -/
theorem u_empty_no_3553 (s : Nat) (hs : 155 ≤ s)
    (h0 : u empty s = true) (h3 : u empty (s + 3) = true)
    (h8 : u empty (s + 8) = true) (h13 : u empty (s + 13) = true) :
    u empty (s + 16) = false := by
  obtain ⟨k, rfl⟩ : ∃ k, s = 155 + k := ⟨s - 155, by omega⟩
  -- s -> s+3 gives histTag (k + 3) = 1
  have ht3 : histTag (k + 3) = 1 := by
    rcases u_empty_gaps_155 k h0 with ⟨_, _, _, _, ht⟩ | ⟨_, _, hu3f, _⟩
    · exact ht
    · rw [hu3f] at h3; cases h3
  -- s+3 -> s+8 gives histTag (k + 8) = 2
  have ht8 : histTag (k + 8) = 2 := by
    rcases u_empty_gaps_155 (k + 3) (by simpa [Nat.add_assoc] using h3) with
      ⟨_, _, h6t, _, _⟩ | ⟨_, _, _, _, _, _, ht⟩
    · have hbad : u empty (155 + k + 6) = false := u_empty_no_33 (155 + k) (by omega) h0 h3
      rw [show 155 + (k + 3) + 3 = 155 + k + 6 by omega, hbad] at h6t; cases h6t
    · rw [ht, ht3]; rfl
  -- s+8 -> s+13 gives histTag (k + 13) = 3
  have ht13 : histTag (k + 13) = 3 := by
    rcases u_empty_gaps_155 (k + 8) (by simpa [Nat.add_assoc] using h8) with
      ⟨_, _, h11t, _, _⟩ | ⟨_, _, _, _, _, _, ht⟩
    · -- if gap at s+8 was 3, then s+8, s+11 are black while s+13 is black -> gap 2, impossible!
      rcases u_empty_gaps_155 (k + 11) (by simpa [Nat.add_assoc] using h11t) with
        ⟨_, h13f, _⟩ | ⟨_, h13f, _⟩ <;>
        (rw [show 155 + (k + 11) + 2 = 155 + k + 13 by omega] at h13f; rw [h13f] at h13; cases h13)
    · rw [ht, ht8]; rfl
  -- Now s+13 -> s+16 cannot be gap 3 because histTag (k + 13) = 3!
  cases h16t : u empty (155 + k + 16)
  · rfl
  · exfalso
    rcases u_empty_gaps_155 (k + 13) (by simpa [Nat.add_assoc] using h13) with
      ⟨h14, h15, _, hc15, _⟩ | ⟨_, _, h16f, _⟩
    · have hforb := gap3_forbids_tags_1_3 (k + 15) (by simpa [Nat.add_assoc] using h16t) hc15
      have h13_14 : histTag (k + 14) = histTag (k + 13) := by
        rw [histTag, show 155 + (k + 13) + 1 = 155 + (k + 13) + 1 from rfl, h14]; rfl
      have h14_15 : histTag (k + 15) = histTag (k + 14) := by
        rw [histTag, show 155 + (k + 14) + 1 = 155 + (k + 13) + 2 by omega, h15]; rfl
      rw [h14_15, h13_14, ht13] at hforb
      exact hforb.2 rfl
    · rw [show 155 + (k + 13) + 3 = 155 + k + 16 by omega] at h16f
      rw [h16f] at h16t
      cases h16t

/-- Period-31 spacing counterexample `gate31` (`Rule30SpacingGapCounterexample`)
is unconditionally excluded from `u empty` after any transient `T`: `gate31` repeats `3-3` every 31 steps. -/
def gate31 (r : Nat) : Bool := decide (r % 31 ∈ [0, 3, 6, 9, 12, 15, 18, 21, 26])

theorem gate31_excluded_from_u_empty :
    ∀ T : Nat, ∃ s : Nat, T ≤ s ∧ u empty s ≠ gate31 s := by
  intro T
  let r0 := T + 155 + (31 - (T + 155) % 31)
  have hr0_ge : 155 ≤ r0 := by omega
  have hr0_T : T ≤ r0 := by omega
  have hm0 : r0 % 31 = 0 := by omega
  have hm3 : (r0 + 3) % 31 = 3 := by omega
  have hm6 : (r0 + 6) % 31 = 6 := by omega
  have hg0 : gate31 r0 = true := by simp [gate31, hm0]
  have hg3 : gate31 (r0 + 3) = true := by simp [gate31, hm3]
  have hg6 : gate31 (r0 + 6) = true := by simp [gate31, hm6]
  by_cases hu0 : u empty r0 = true
  · by_cases hu3 : u empty (r0 + 3) = true
    · have hu6 := u_empty_no_33 r0 hr0_ge hu0 hu3
      exact ⟨r0 + 6, by omega, by rw [hu6, hg6]; decide⟩
    · exact ⟨r0 + 3, by omega, by rw [Bool.eq_false_iff.mpr hu3, hg3]; decide⟩
  · exact ⟨r0, hr0_T, by rw [Bool.eq_false_iff.mpr hu0, hg0]; decide⟩

#check @u_empty_no_33
#check @u_empty_no_3553
#check @gate31_excluded_from_u_empty
#print axioms u_empty_no_33
#print axioms u_empty_no_3553
#print axioms gate31_excluded_from_u_empty

end Rule30UTrapForbiddenWords
end Ruliology.CellularAutomata
