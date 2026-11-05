/-
  FrontierSelection.lean -- the local output-choice lemma for nonterminal closure.

  CONTEXT.  T_W is the prefix-closed tree of free-bit prefixes whose reconstruction column r avoids
  010 past the cutoff W.  For a prefix of n free bits, r is determined on [0, 2n-1].  Appending the
  free bit x_n determines r[2n] and r[2n+1], and exactly two new 010-windows can appear:

      ABC = (r[2n-2], r[2n-1], r[2n])
      BCD = (r[2n-1], r[2n], r[2n+1])

  C = r[2n] does not depend on x_n (d(2n) = 1 constantly), and r[2n+1] = x_n XOR phi_{2n+1} with
  phi determined by the prefix.  So the OUTPUT bit D := r[2n+1] is freely selectable, by taking
  x_n := D XOR phi_{2n+1}.

  THE LEMMA: selecting D := (not B) && C makes BCD != 010 AND makes CDE != 010 for EVERY E --
  a window whose third bit is not yet known.  That second guarantee is what carries the induction.

  This single choice protects two consecutive windows.  The hope is that from any surviving
  nonterminal prefix one can always extend, and iterate to an infinite avoiding path.

  SCOPE OF WHAT IS ACTUALLY COMPILED HERE: only the Boolean lemmas below.  This file does NOT import
  `reconLeft`, does not define the avoidance tree, and does not construct an infinite path.  Turning
  the Boolean lemma into the extension theorem needs (i) selectability of the newest boundary bit --
  `phi_{2n+1}` must not depend on `x_n` -- (ii) the determined-cell bookkeeping, and (iii) composition.
  Until those are done, "refutes universal rigidity-only recurrence" is NOT established.

  NOTE on why a footprint measurement does not obstruct this: the footprint of phi_{2n+1} governs how
  hard D is to COMPUTE.  It says nothing about how hard D is to PROVE SAFE.  The safety proof is a
  3-bit case split on (B, C, D, E) -- see `choose_output_avoids_two_windows`.  An earlier claim that
  "unbounded footprint => no finite case split can prove the successor theorem" is withdrawn.
-/

namespace FrontierSelection

/-- Selecting the new output bit as `(!b) && c` forbids `010` in the window it closes and in the
    next window, whatever the (not yet determined) following bit `e` turns out to be. -/
theorem choose_output_avoids_two_windows (b c e : Bool) :
    ¬ (b = false ∧ c = true ∧ ((!b) && c) = false) ∧
    ¬ (c = false ∧ ((!b) && c) = true ∧ e = false) := by
  cases b <;> cases c <;> cases e <;> decide

/-- Same statement in the `=`-style shape used by the reconstruction: the selected value is never
    the middle of a `010` with its two neighbours. -/
theorem selected_never_centre (b c : Bool) :
    ((!b) && c) = true → ¬ (b = false ∧ c = false) := by
  cases b <;> cases c <;> decide

/-- The right-hand exclusion, non-vacuously: it genuinely involves the not-yet-determined `e`.
    NOTE: an earlier `rule_closes_both_sides` in this file stated this as
    `¬ (c = false ∧ true = false)`, which is automatic because `true = false` is impossible and
    therefore says nothing. That lemma was vacuous and has been removed. Use
    `choose_output_avoids_two_windows` (which quantifies over `e` correctly) or this. -/
theorem right_side_excludes_010 (b c e : Bool) :
    ¬ (c = false ∧ ((!b) && c) = true ∧ e = false) := by
  cases b <;> cases c <;> cases e <;> decide

end FrontierSelection

#check @FrontierSelection.choose_output_avoids_two_windows
#check @FrontierSelection.selected_never_centre
#check @FrontierSelection.right_side_excludes_010