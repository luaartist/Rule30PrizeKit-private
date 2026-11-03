import ErrorConnector_Section3_GeneralPeriodAndBlockTree
import TriangleProved

/-!
# T1: Kernel-Checked Classifier & Proof-Producing Exclusion Bridges for `P = 3..8` (504 Words)

Implements Task `T1` (`README.md` §5) with all Round-3/Round-4 corrections:
1. **No duplicated triangle induction**: imports `TriangleProved` and reuses
   `Rule30Triangle.triangle_depth`, `Rule30Triangle.neg`, and `Rule30Triangle.neg_add_two`
   directly, and reuses `Rule30Jen.cell_eq_false_of_lt` for left-exterior support.
2. **Exact word count**: `∑_{P=3..8} 2^P = 8 + 16 + 32 + 64 + 128 + 256 = 504` words (`wordsP3to8_length`).
3. **Separated `p_min = 1` (unconditional) vs `p_min = 2` (conditional on `Q01`)**:
   - `minPeriod W = 1` (`12` words: `0^P` and `1^P` across `P = 3..8`): unconditionally excluded
     for **all** transients `T` by `Rule30Prize.center_not_eventually_constant`
     (`not_wordPeriodicFrom_of_isConstantWordBool`), and for the `6` all-true words `1^P` also
     constructively (`0 Classical.choice`) by `not_wordPeriodicFrom_of_isAllTrueWordBool`.
   - `minPeriod W = 2` (`6` words: `(01)^{P/2}`, `(10)^{P/2}` at `P = 4, 6, 8`): reduced to open
     hypothesis `(hQ : Rule30PeriodTwo.Q01)` for all transients `T` by
     `Rule30PeriodTwo.not_eventually_period_two_of_Q01`
     (`not_wordPeriodicFrom_of_dividesTwoPeriodBool_of_Q01`).
   - Non-primitive words with `minPeriod W = 3` (`6` words at `P = 6`) or `minPeriod W = 4`
     (`12` words at `P = 8`) reduce to the `P = 3` (`C3s001`, `C3w w011`) and `P = 4` (`C3 w`)
     skeleton obligations.
   - Primitive `P = 8` words rotating to `01111111` or `00000011` (`16` words): unconditionally
     excluded for all transients `T` by `Rule30StripCertificates.not_eventually_01111111` and
     `not_eventually_00000011` together with `not_wordPeriodicFrom_of_rotateWord_excluded`.
4. **Phase-and-parity-sensitive triangle onset exclusion**:
   - Proves `not_wordPeriodicFrom_of_trueRun_even_depth`: a true run of length `d + 1` starting at
     phase `r` (so at time `s = T + r`) forces `cell (T + r) (-d) = true` when `d` is **even**,
     which contradicts exterior support `cell (T + r) (-d) = false` when `T + r < d`
     (i.e. `r < d` and `T < d - r`). Across the `504` words, this fires on a non-empty bounded
     onset range `T < d - r` for `108` words (`count_bounded_even_triangle_excluded`).
-/

namespace Ruliology.SubdiagInversion.PeriodicWordClassifierP3to8

open Ruliology.CellularAutomata.Rule30Jen
open Ruliology.CellularAutomata.Rule30Prize
open Ruliology.CellularAutomata.Rule30DrivenLeft
open Ruliology.CellularAutomata.Rule30PeriodTwo
open Rule30Triangle

/-! ### 1. Bridge lemmas reusing `Rule30Triangle` and `Rule30Jen.cell_eq_false_of_lt` -/

theorem neg_even_true : ∀ m : Nat, neg (2 * m) true = true
  | 0 => rfl
  | m + 1 => by
      have h : 2 * (m + 1) = (2 * m) + 2 := by omega
      rw [h, neg_add_two]
      exact neg_even_true m

theorem neg_true_of_mod_two_eq_zero {d : Nat} (hd : d % 2 = 0) : neg d true = true := by
  have hd2 : d = 2 * (d / 2) := by omega
  rw [hd2]
  exact neg_even_true (d / 2)

theorem exterior_left_false (s d : Nat) (hlt : s < d) :
    cell s (-(d : Int)) = false :=
  cell_eq_false_of_lt s (-(d : Int)) (by omega)

/-! ### 2. Periodic word semantics and proof-producing exclusion bridges -/

/-- The center column follows finite word `W` periodically from onset `T`
    (matching `Rule30StripCertificates.EventuallyWord` at fixed onset `T`). -/
def WordPeriodicFrom (W : List Bool) (T : Nat) : Prop :=
  0 < W.length ∧ ∀ t : Nat, T ≤ t → cell t 0 = W.getD ((t - T) % W.length) false

/-- Phase-and-parity boolean check: `W` has a cyclic run of `d + 1` trues starting at phase `r`. -/
def hasTrueRunAtPhase (W : List Bool) (r d : Nat) : Bool :=
  decide (0 < W.length) &&
    (List.range (d + 1)).all (fun i => W.getD ((r + i) % W.length) false)

/-- **Phase-and-parity bounded-onset exclusion (`[propext, Quot.sound]`, `0 sorryAx`).**
    Reuses `Rule30Triangle.triangle_depth` and `Rule30Jen.cell_eq_false_of_lt`:
    if `W` has a cyclic true-run of length `d + 1` starting at phase `r`, and `d` is **even**,
    then `WordPeriodicFrom W T` is impossible whenever `T + r < d`. -/
theorem not_wordPeriodicFrom_of_trueRun_even_depth
    (W : List Bool) (r d T : Nat)
    (hrun : hasTrueRunAtPhase W r d = true)
    (heven : d % 2 = 0)
    (hlt : T + r < d) :
    ¬ WordPeriodicFrom W T := by
  intro ⟨_, hper⟩
  unfold hasTrueRunAtPhase at hrun
  rcases Bool.and_eq_true_iff.mp hrun with ⟨_, hall⟩
  have htrue : ∀ i : Nat, i ≤ d → cell ((T + r) + i) 0 = true := by
    intro i hi
    have hmem : i ∈ List.range (d + 1) := List.mem_range.mpr (by omega)
    have hi_true : W.getD ((r + i) % W.length) false = true :=
      List.all_eq_true.mp hall i hmem
    have hstep : T ≤ (T + r) + i := by omega
    have hcell := hper ((T + r) + i) hstep
    have hsub : ((T + r) + i) - T = r + i := by omega
    rw [hsub, hi_true] at hcell
    exact hcell
  have htri : cell (T + r) (-(d : Int)) = neg d true :=
    triangle_depth d (T + r) htrue
  rw [neg_true_of_mod_two_eq_zero heven] at htri
  have hext : cell (T + r) (-(d : Int)) = false :=
    exterior_left_false (T + r) d hlt
  rw [htri] at hext
  exact Bool.noConfusion hext

/-- Boolean check that `W` is all-true (`1^P`). -/
def isAllTrueWordBool (W : List Bool) : Bool :=
  decide (0 < W.length) &&
    (List.range W.length).all (fun i => W.getD i false)

/-- **Constructive (`0 Classical.choice`, `[propext, Quot.sound]`) arbitrary-onset exclusion of `1^P`:**
    At `r = 0` and even depth `d = 2 * (T / 2 + 1) > T`, `Rule30Triangle.triangle_depth` forces
    `cell T (-d) = true` while `exterior_left_false` forces `cell T (-d) = false`. -/
theorem not_wordPeriodicFrom_of_isAllTrueWordBool
    (W : List Bool) (hallTrue : isAllTrueWordBool W = true) (T : Nat) :
    ¬ WordPeriodicFrom W T := by
  intro ⟨hWpos, hper⟩
  unfold isAllTrueWordBool at hallTrue
  rcases Bool.and_eq_true_iff.mp hallTrue with ⟨_, hall⟩
  let m : Nat := T / 2 + 1
  let d : Nat := 2 * m
  have htrue : ∀ i : Nat, i ≤ d → cell (T + i) 0 = true := by
    intro i _
    have hmem : (i % W.length) ∈ List.range W.length :=
      List.mem_range.mpr (Nat.mod_lt i hWpos)
    have hi_true : W.getD (i % W.length) false = true :=
      List.all_eq_true.mp hall (i % W.length) hmem
    have hcell := hper (T + i) (by omega)
    have hsub : (T + i) - T = i := by omega
    rw [hsub, hi_true] at hcell
    exact hcell
  have htri : cell T (-(d : Int)) = neg d true :=
    triangle_depth d T htrue
  have heven : neg d true = true := neg_even_true m
  rw [heven] at htri
  have hext : cell T (-(d : Int)) = false :=
    exterior_left_false T d (by omega)
  rw [htri] at hext
  exact Bool.noConfusion hext

/-- Boolean check that `W` is constant (`minPeriod W = 1`). -/
def isConstantWordBool (W : List Bool) : Bool :=
  decide (0 < W.length) &&
    (List.range W.length).all (fun i => W.getD i false == W.getD 0 false)

/-- **Unconditional proof-producing bridge to `Rule30Prize.center_not_eventually_constant` (`0 sorryAx`).**
    Any constant word `W` (`0^P` or `1^P`, the 12 words with `minPeriod W = 1` across `P = 3..8`)
    is unconditionally excluded for **every** transient `T` (no open hypothesis parameter). -/
theorem not_wordPeriodicFrom_of_isConstantWordBool
    (W : List Bool) (hconst : isConstantWordBool W = true) (T : Nat) :
    ¬ WordPeriodicFrom W T := by
  intro ⟨hWpos, hper⟩
  unfold isConstantWordBool at hconst
  rcases Bool.and_eq_true_iff.mp hconst with ⟨_, hall⟩
  have h0 : ∀ k : Nat, W.getD (k % W.length) false = W.getD 0 false := by
    intro k
    have hmem : (k % W.length) ∈ List.range W.length :=
      List.mem_range.mpr (Nat.mod_lt k hWpos)
    exact beq_iff_eq.mp (List.all_eq_true.mp hall (k % W.length) hmem)
  apply center_not_eventually_constant
  refine ⟨T, W.getD 0 false, ?_⟩
  intro t ht
  show cell t 0 = W.getD 0 false
  rw [hper t ht, h0 (t - T)]

/-- Boolean check that `W` has period dividing 2 (`W[(i + 2) % P] == W[i % P]` for all `i < P`). -/
def dividesTwoPeriodBool (W : List Bool) : Bool :=
  decide (0 < W.length) &&
    (List.range W.length).all (fun i =>
      W.getD ((i + 2) % W.length) false == W.getD (i % W.length) false)

/-- **Conditional proof-producing bridge to `Rule30PeriodTwo.not_eventually_period_two_of_Q01` (`0 sorryAx`).**
    Requires the explicit open hypothesis `(hQ : Rule30PeriodTwo.Q01)`: under `Q01`, any word `W`
    with `dividesTwoPeriodBool W = true` (including the 6 alternating words with `minPeriod W = 2`
    at `P = 4, 6, 8`) is excluded for every transient `T`. -/
theorem not_wordPeriodicFrom_of_dividesTwoPeriodBool_of_Q01
    (hQ : Q01) (W : List Bool) (h2 : dividesTwoPeriodBool W = true) (T : Nat) :
    ¬ WordPeriodicFrom W T := by
  intro ⟨hWpos, hper⟩
  unfold dividesTwoPeriodBool at h2
  rcases Bool.and_eq_true_iff.mp h2 with ⟨_, hall⟩
  have hstep2 : ∀ k : Nat, W.getD ((k + 2) % W.length) false = W.getD (k % W.length) false := by
    intro k
    have hmem : (k % W.length) ∈ List.range W.length :=
      List.mem_range.mpr (Nat.mod_lt k hWpos)
    have hk := List.all_eq_true.mp hall (k % W.length) hmem
    have heq : W.getD (((k % W.length) + 2) % W.length) false =
        W.getD ((k % W.length) % W.length) false := beq_iff_eq.mp hk
    rw [Nat.mod_add_mod, Nat.mod_mod] at heq
    exact heq
  have hp2 : ∀ t : Nat, T ≤ t → center (t + 2) = center t := by
    intro t ht
    show cell (t + 2) 0 = cell t 0
    rw [hper (t + 2) (by omega), hper t ht]
    have hsub : (t + 2) - T = (t - T) + 2 := by omega
    rw [hsub]
    exact hstep2 (t - T)
  exact not_eventually_period_two_of_Q01 hQ ⟨T, hp2⟩

/-- Left rotation of `W` by `k` positions, presented as a length-preserving index map. -/
def rotateWord (W : List Bool) (k : Nat) : List Bool :=
  (List.range W.length).map (fun i => W.getD ((i + k) % W.length) false)

theorem rotateWord_length (W : List Bool) (k : Nat) :
    (rotateWord W k).length = W.length := by
  simp [rotateWord]

theorem getD_map_range (n : Nat) (f : Nat → Bool) (i : Nat) (hi : i < n) :
    ((List.range n).map f).getD i false = f i := by
  simp [List.getD, hi]

/-- **Rotation shift lemma (`0 sorryAx`).** If `W` is periodic from onset `T`, then
    `rotateWord W k` is periodic from onset `T + k`. -/
theorem wordPeriodicFrom_rotateWord
    {W : List Bool} {T : Nat} (h : WordPeriodicFrom W T) (k : Nat) :
    WordPeriodicFrom (rotateWord W k) (T + k) := by
  rcases h with ⟨hWpos, hper⟩
  refine ⟨by rw [rotateWord_length]; exact hWpos, ?_⟩
  intro t ht
  rw [hper t (by omega)]
  rw [rotateWord_length]
  have hlt : (t - (T + k)) % W.length < W.length := Nat.mod_lt _ hWpos
  unfold rotateWord
  rw [getD_map_range W.length (fun i => W.getD ((i + k) % W.length) false)
      ((t - (T + k)) % W.length) hlt]
  have hmod : (((t - (T + k)) % W.length) + k) % W.length = (t - T) % W.length := by
    rw [Nat.mod_add_mod]
    have hsum : (t - (T + k)) + k = t - T := by omega
    rw [hsum]
  rw [hmod]

/-- **Rotation exclusion transfer (`0 sorryAx`).** If `rotateWord W k` is excluded for every
    onset `T'`, then `W` is excluded for every onset `T`. -/
theorem not_wordPeriodicFrom_of_rotateWord_excluded
    {W : List Bool} {k : Nat}
    (hexcl : ∀ T' : Nat, ¬ WordPeriodicFrom (rotateWord W k) T')
    (T : Nat) :
    ¬ WordPeriodicFrom W T :=
  fun h => hexcl (T + k) (wordPeriodicFrom_rotateWord h k)

/-! ### 3. Finite combinatorics of all 504 words (`P = 3..8`) -/

set_option maxRecDepth 200000

/-- All binary words of length `n`. -/
def allWords : Nat → List (List Bool)
  | 0 => [[]]
  | n + 1 => (allWords n).map (false :: ·) ++ (allWords n).map (true :: ·)

/-- All words of lengths `P = 3..8`. -/
def wordsP3to8 : List (List Bool) :=
  allWords 3 ++ allWords 4 ++ allWords 5 ++ allWords 6 ++ allWords 7 ++ allWords 8

/-- **Kernel check (`0 axioms`):** There are `504` words across `P = 3..8`. -/
theorem wordsP3to8_length : wordsP3to8.length = 504 := rfl

/-- Minimal positive period `p ≤ W.length` dividing `W.length`. -/
def isPeriod (W : List Bool) (p : Nat) : Bool :=
  (0 < p) && (W.length % p == 0) &&
    (List.range W.length).all (fun i => W.getD ((i + p) % W.length) false == W.getD i false)

def minPeriod (W : List Bool) : Nat :=
  match (List.range W.length).find? (fun d => isPeriod W (d + 1)) with
  | some d => d + 1
  | none => W.length

/-- Lexicographic `≤` on `List Bool`. -/
def listBoolLe : List Bool → List Bool → Bool
  | [], _ => true
  | _ :: _, [] => false
  | a :: as, b :: bs => if a == b then listBoolLe as bs else (!a && b)

/-- Canonical necklace representative under `rotateWord`. -/
def necklaceRep (W : List Bool) : List Bool :=
  (List.range W.length).foldl
    (fun best k =>
      let cand := rotateWord W k
      if listBoolLe cand best then cand else best)
    W

/-- Smallest rotation `k < W.length` such that `rotateWord W k = necklaceRep W`. -/
def rotToNecklace (W : List Bool) : Nat :=
  let rep := necklaceRep W
  match (List.range W.length).find? (fun k => rotateWord W k == rep) with
  | some k => k
  | none => 0

/-- Whether `W` has at least one phase `r` and even depth `d ≥ 2` with `r < d` and
    `hasTrueRunAtPhase W r d = true` (so `not_wordPeriodicFrom_of_trueRun_even_depth` excludes
    non-empty bounded onsets `T < d - r`). -/
def hasBoundedEvenTriangleExclusion (W : List Bool) : Bool :=
  (List.range W.length).any (fun r =>
    (List.range W.length).any (fun d =>
      decide (2 ≤ d ∧ d % 2 = 0 ∧ r < d) && hasTrueRunAtPhase W r d))

/-! ### 4. Kernel-verified census theorems across all 504 words -/

/-- Every word `W ∈ wordsP3to8` recovers `necklaceRep W` via `rotateWord W (rotToNecklace W)`. -/
theorem all_504_rotate_to_necklace :
    wordsP3to8.all (fun W => rotateWord W (rotToNecklace W) == necklaceRep W) = true := by
  decide

/-- Exact count of words with `minPeriod W = 1` (`0^P` and `1^P` for `P = 3..8`): `12`. -/
theorem count_minPeriod_eq_1 :
    (wordsP3to8.filter (fun W => minPeriod W == 1)).length = 12 := by
  decide

/-- Exact count of words with `isConstantWordBool W = true`: `12`. -/
theorem count_isConstantWordBool :
    (wordsP3to8.filter isConstantWordBool).length = 12 := by
  decide

/-- Exact count of words with `isAllTrueWordBool W = true` (`1^P` for `P = 3..8`): `6`. -/
theorem count_isAllTrueWordBool :
    (wordsP3to8.filter isAllTrueWordBool).length = 6 := by
  decide

/-- Exact count of words with `minPeriod W = 2` (`(01)^{P/2}`, `(10)^{P/2}` for `P = 4,6,8`): `6`. -/
theorem count_minPeriod_eq_2 :
    (wordsP3to8.filter (fun W => minPeriod W == 2)).length = 6 := by
  decide

/-- Exact count of words where `dividesTwoPeriodBool W = true` (`p_min ∣ 2`): `18`. -/
theorem count_dividesTwoPeriod :
    (wordsP3to8.filter dividesTwoPeriodBool).length = 18 := by
  decide

/-- Exact count of non-primitive words with `minPeriod W = 3` (at `P = 6`): `6`. -/
theorem count_nonprimitive_minPeriod_3 :
    (wordsP3to8.filter (fun W => (W.length > 3) && (minPeriod W == 3))).length = 6 := by
  decide

/-- Exact count of non-primitive words with `minPeriod W = 4` (at `P = 8`): `12`. -/
theorem count_nonprimitive_minPeriod_4 :
    (wordsP3to8.filter (fun W => (W.length > 4) && (minPeriod W == 4))).length = 12 := by
  decide

/-- Exact count of primitive words (`minPeriod W == W.length`) across `P = 3..8`: `468`. -/
theorem count_primitive_words :
    (wordsP3to8.filter (fun W => minPeriod W == W.length)).length = 468 := by
  decide

def w01111111 : List Bool := [false, true, true, true, true, true, true, true]
def w00000011 : List Bool := [false, false, false, false, false, false, true, true]

/-- Exact count of words in `wordsP3to8` that rotate to `01111111` or `00000011`
    (unconditionally excluded for all `T` by `Rule30StripCertificates`): `16`. -/
theorem count_stripCert_excluded_P8 :
    (wordsP3to8.filter (fun W =>
      (necklaceRep W == w01111111) || (necklaceRep W == w00000011))).length = 16 := by
  decide

/-- Exact count of words in `wordsP3to8` where `not_wordPeriodicFrom_of_trueRun_even_depth`
    excludes a non-empty bounded onset range `T < d - r` (`hasBoundedEvenTriangleExclusion`): `108`. -/
theorem count_bounded_even_triangle_excluded :
    (wordsP3to8.filter hasBoundedEvenTriangleExclusion).length = 108 := by
  decide

/-! ### 5. Full type (`#check`) + axiom (`#print axioms`) audit -/

#check @Rule30Triangle.triangle_depth
#print axioms Rule30Triangle.triangle_depth
#check @not_wordPeriodicFrom_of_trueRun_even_depth
#print axioms not_wordPeriodicFrom_of_trueRun_even_depth
#check @not_wordPeriodicFrom_of_isAllTrueWordBool
#print axioms not_wordPeriodicFrom_of_isAllTrueWordBool
#check @not_wordPeriodicFrom_of_isConstantWordBool
#print axioms not_wordPeriodicFrom_of_isConstantWordBool
#check @not_wordPeriodicFrom_of_dividesTwoPeriodBool_of_Q01
#print axioms not_wordPeriodicFrom_of_dividesTwoPeriodBool_of_Q01
#check @wordPeriodicFrom_rotateWord
#print axioms wordPeriodicFrom_rotateWord
#check @not_wordPeriodicFrom_of_rotateWord_excluded
#print axioms not_wordPeriodicFrom_of_rotateWord_excluded
#check @wordsP3to8_length
#print axioms wordsP3to8_length
#check @all_504_rotate_to_necklace
#print axioms all_504_rotate_to_necklace
#check @count_minPeriod_eq_1
#print axioms count_minPeriod_eq_1
#check @count_isConstantWordBool
#print axioms count_isConstantWordBool
#check @count_isAllTrueWordBool
#print axioms count_isAllTrueWordBool
#check @count_minPeriod_eq_2
#print axioms count_minPeriod_eq_2
#check @count_dividesTwoPeriod
#print axioms count_dividesTwoPeriod
#check @count_nonprimitive_minPeriod_3
#print axioms count_nonprimitive_minPeriod_3
#check @count_nonprimitive_minPeriod_4
#print axioms count_nonprimitive_minPeriod_4
#check @count_primitive_words
#print axioms count_primitive_words
#check @count_stripCert_excluded_P8
#print axioms count_stripCert_excluded_P8
#check @count_bounded_even_triangle_excluded
#print axioms count_bounded_even_triangle_excluded

end Ruliology.SubdiagInversion.PeriodicWordClassifierP3to8
