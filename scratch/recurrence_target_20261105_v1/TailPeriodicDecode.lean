-- TailPeriodicDecode.lean — the generic decoder contract. No imports, no reconstruction, no namespace.
-- Pure Nat arithmetic, so it compiles in seconds and cannot destabilise the main module.

/-- Repeated application of the tail period: `f (n + P*k) = f n` for `n` in the periodic tail. -/
theorem tail_shift {β : Type} (f : Nat → β) (T P : Nat)
    (hper : ∀ t, T ≤ t → f (t + P) = f t) :
    ∀ (n k : Nat), T ≤ n → f (n + P * k) = f n := by
  intro n k
  induction k with
  | zero => intro _; rw [Nat.mul_zero, Nat.add_zero]
  | succ k ih =>
    intro hn
    have hle : T ≤ n + P * k := by omega
    have heq : n + P * (k + 1) = n + P * k + P := by rw [Nat.mul_succ, Nat.add_assoc]
    rw [heq, hper (n + P * k) hle, ih hn]

/-- **Decoder.** A tail-periodic `f` is recovered from its samples at
    `0 … T-1, T … T+P-1` by evaluating at the representative
    `ρ t = if t < T then t else T + (t - T) % P`.

    Transient case immediate; tail case decomposes `t = ρ t + P * ((t-T)/P)` by quotient–remainder and
    applies `tail_shift`. Note it needs neither injectivity nor choice — it is an equality of values. -/
theorem tail_periodic_decode {β : Type} (f : Nat → β) (T P : Nat) (hP : 0 < P)
    (hper : ∀ t, T ≤ t → f (t + P) = f t) :
    ∀ t, f t = f (if t < T then t else T + (t - T) % P) := by
  intro t
  by_cases ht : t < T
  · rw [if_pos ht]
  · rw [if_neg ht]
    have h1 : P * ((t - T) / P) + (t - T) % P = t - T := Nat.div_add_mod (t - T) P
    have hdec : t = T + (t - T) % P + P * ((t - T) / P) := by
      calc t = T + (t - T) := by omega
        _ = T + (P * ((t - T) / P) + (t - T) % P) := by rw [h1]
        _ = T + (t - T) % P + P * ((t - T) / P) := by omega
    have key := tail_shift f T P hper (T + (t - T) % P) ((t - T) / P) (by omega)
    rw [← hdec] at key
    exact key

#check @tail_shift
#check @tail_periodic_decode
#print axioms tail_shift
#print axioms tail_periodic_decode