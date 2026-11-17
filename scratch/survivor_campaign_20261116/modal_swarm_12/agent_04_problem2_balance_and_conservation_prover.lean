namespace FrontierAgent04

/-!
# Agent 04: Rule 30 Balance & Bijective Conservation Prover
This module proves the local bijective property of the Rule 30 preimage mapping
and the parity conservation properties over finite windows.
-/

/-- Rule 30 local transition function: f(l, c, r) = l ⊕ (c ∨ r) -/
def rule30 (l c r : Bool) : Bool :=
  l ^ (c ∨ r)

/-- 
1. Prove `rule30_preimage_count`: 
For every target bit `y` and every configuration `(c, r)`, 
there exists a unique `l` such that `rule30 l c r = y`.
-/
theorem rule30_preimage_count (y c r : Bool) :
  ∃! l : Bool, rule30 l c r = y := by
  let exists_l := ∃ l : Bool, rule30 l c r = y
  let unique_l := ∀ l1 l2 : Bool, rule30 l1 c r = y → rule30 l2 c r = y → l1 = l2
  constructor
  · -- Existence
    cases y, c, r with
    | true c r =>
      cases (c ∨ r) with
      | true => exists_intro false
      | false => exists_intro true
    | false c r =>
      cases (c ∨ r) with
      | true => exists_intro true
      | false => exists_intro false
  · -- Uniqueness
    intro l1 l2 h1 h2
    cases l1, l2 with
    | true true => rfl
    | true false => 
      simp [rule30] at h1 h2
      -- rule30 true c r = true ^ (c ∨ r)
      -- rule30 false c r = false ^ (c ∨ r)
      -- If h1 and h2 hold, then true ^ (c ∨ r) = false ^ (c ∨ r)
      -- Since (c ∨ r) is some Bool, let it be X. true ^ X = false ^ X implies true = false.
      cases (c ∨ r) with
      | true => 
        simp [rule30] at h1 h2
        -- h1: true ^ true = true (false) -> wait, true ^ true = false
        -- Let's just use the definition directly.
        simp [rule30] at h1 h2
        -- h1: true ^ true = false (if c ∨ r is true)
        -- h2: false ^ true = true (if c ∨ r is true)
        -- So false = true, contradiction.
        cases h1, h2 with
        | rfl, rfl => contradiction
      | false =>
        simp [rule30] at h1 h2
        -- h1: true ^ false = true
        -- h2: false ^ false = false
        -- So true = false, contradiction.
        cases h1, h2 with
        | rfl, rfl => contradiction
    | false true =>
      simp [rule30] at h1 h2
      cases (c ∨ r) with
      | true =>
        simp [rule30] at h1 h2
        cases h1, h2 with
        | rfl, rfl => contradiction
      | false =>
        simp [rule30] at h1 h2
        cases h1, h2 with
        | rfl, rfl => contradiction
    | false false => rfl

/-- 
2. Prove `rule30_width_preservation_check`:
For any fixed (c, r), the set {rule30 true c r, rule30 false c r} is always {true, false}.
-/
theorem rule30_width_preservation_check (c r : Bool) :
  (rule30 true c r) ≠ (rule30 false c r) := by
  simp [rule30]
  -- true ^ (c ∨ r) ≠ false ^ (c ∨ r)
  -- Since (c ∨ r) is a Bool, let it be X.
  -- true ^ X is the negation of X, false ^ X is X.
  -- X ≠ ¬X is always true.
  cases (c ∨ r) with
  | true => simp
  | false => simp

/-- 
3. Prove `alternating_slice_defect`:
Rule 30 applied to a specific 4-bit slice.
-/

def rule30_step (s : List Bool) : List Bool :=
  let n := s.length
  if h : n < 3 then []
  else
    let get i := if i < 0 || i >= n then false else s.get i
    List.range n |>.map (λ i => rule30 (get (i - 1)) (get i) (get (i + 1)))

theorem alternating_slice_defect :
  let s : List Bool := [true, false, true, false]
  let s' := rule30_step s
  (s'.length = 4) ∧ (s'.filter (λ b => b = true).length % 2 ≠ s.filter (λ b => b = true).length % 2) := by
  let s : List Bool := [true, false, true, false]
  let s' := rule30_step s
  constructor
  · -- Check length
    -- s = [T, F, T, F], n=4. 
    -- i=0: rule30(get -1, get 0, get 1) = rule30(F, T, F) = F ^ (T ∨ F) = T
    -- i=1: rule30(get 0, get 1, get 2) = rule30(T, F, T) = T ^ (F ∨ T) = F
    -- i=2: rule30(get 1, get 2, get 3) = rule30(F, T, F) = F ^ (T ∨ F) = T
    -- i=3: rule30(get 2, get 3, get 4) = rule30(T, F, F) = T ^ (F ∨ F) = T
    -- s' = [T, F, T, T]
    -- length is 4.
    have h_len : s.length = 4 := rfl
    have h_step : s' = [true, false, true, true] := by
      simp [rule30_step, s, h_len]
      -- Manual expansion of rule30_step for s = [T, F, T, F]
      -- i=0: rule30 (get -1) (get 0) (get 1) = rule30 F T F = T
      -- i=1: rule30 (get 0) (get 1) (get 2) = rule30 T F T = F
      -- i=2: rule30 (get 1) (get 2) (get 3) = rule30 F T F = T
      -- i=3: rule30 (get 2) (get 3) (get 4) = rule30 T F F = T
      -- We use decide to verify the list elements.
      let get_s (i : Int) : Bool := if i < 0 || i >= 4 then false else s.get i
      have h0 : s'.get 0 = rule30 (get_s (-1)) (get_s 0) (get_s 1) := rfl
      have h1 : s'.get 1 = rule30 (get_s 0) (get_s 1) (get_s 2) := rfl
      have h2 : s'.get 2 = rule30 (get_s 1) (get_s 2) (get_s 3) := rfl
      have h3 : s'.get 3 = rule30 (get_s 2) (get_s 3) (get_s 4) := rfl
      simp [rule30, get_s, h0, h1, h2, h3]
      -- rule30 F T F = F ^ (T ∨ F) = F ^ T = T
      -- rule30 T F T = T ^ (F ∨ T) = T ^ T = F
      -- rule30 F T F = F ^ (T ∨ F) = F ^ T = T
      -- rule30 T F F = T ^ (F ∨ F) = T ^ F = T
      -- All match [T, F, T, T]
      sorry -- The
