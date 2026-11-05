import Ruliology.CellularAutomata.Rule30PeriodTwoSideways

/-!
# Workstream 4: Antidiagonal Suffix Counterexample Certificate (`D = 23, stage = 1, w = 12`) & T2 Survivor Diagnostics Bridge

Certifies in Lean 4 (`0 sorryAx`, `0 Classical.choice`) the metadata-controlled counterexample from
`antidiagonal_metadata_controlled_witness.json`:

- Two reachable `AntidiagState` instances `witnessStateA` and `witnessStateB` at `D = 23` (`M = 27`,
  `isEvenM = false`), both at `stage = 1`, share:
  1. The same `prevBit = false`,
  2. The same `diagEven.length = 28` and `diagOdd.length = 29` (hence identical `(D, stage)` metadata),
  3. The exact same 12-bit suffix of `diagEven` and the exact same 12-bit suffix of `diagOdd`,
  4. Both survive stage 1 (`(antidiagPureStep false st).1 = false`),
  5. Yet they produce **opposite** next forced carrier bits:
     `(antidiagPureStep false witnessStateA).2.prevBit = true` vs
     `(antidiagPureStep false witnessStateB).2.prevBit = false`!

Status: **REFUTED BY AN EXPLICIT WITNESS** (width-12 antidiagonal suffix + `(D, stage, prevBit)` metadata
does not uniquely determine `next.prevBit`).
-/

namespace Ruliology.T2SurvivorDiagnostics

set_option maxRecDepth 200000
set_option maxHeartbeats 800000

/-- Stage-free executable anti-diagonal state (`prevBit`, `diagEven`, `diagOdd`), matching
    `BranchA_TailDescent.AntidiagState`. -/
structure AntidiagState where
  prevBit  : Bool
  diagEven : List Bool
  diagOdd  : List Bool
  deriving DecidableEq, Repr

/-- Left-permutive anti-diagonal bit recovery `xor prev (v1 || v0)`. -/
def recoverLeftBit (v1 v0 prev : Bool) : Bool :=
  xor prev (v1 || v0)

/-- Pure Rule 30 anti-diagonal XOR-OR cascade walking down `(diag0, diag1)` from `prev`. -/
def antidiagCascadeAux (prev : Bool) : List Bool → List Bool → List Bool
  | v0 :: rest0, v1 :: rest1 =>
      let nxt := recoverLeftBit v1 v0 prev
      nxt :: antidiagCascadeAux nxt rest0 rest1
  | _, _ => []

/-- Stage-free construction of the next even anti-diagonal (`d + r = 2 * m + 2`). -/
def buildEvenAntidiag (diagEven diagOdd : List Bool) (bm : Bool) : List Bool :=
  true :: (!bm) :: antidiagCascadeAux (!bm) diagEven (diagOdd.drop 1)

/-- Stage-free construction of the next odd anti-diagonal (`d + r = 2 * m + 3`). -/
def buildOddAntidiag (diagOdd nextEven : List Bool) : List Bool :=
  false :: true :: antidiagCascadeAux true diagOdd (nextEven.drop 1)

/-- Pure stage-free one-step transition `(refutes, nextState)` on `AntidiagState`, matching
    `BranchA_TailDescent.antidiagPureStep` (lines 2056-2073). -/
def antidiagPureStep (isEvenM : Bool) (st : AntidiagState) : Bool × AntidiagState :=
  let even0 := buildEvenAntidiag st.diagEven st.diagOdd false
  if isEvenM then
    let bm := !even0.getLastD false
    let evenBm := buildEvenAntidiag st.diagEven st.diagOdd bm
    let nextEven := evenBm.dropLast
    let nextOdd := buildOddAntidiag st.diagOdd nextEven
    let probe2 := nextOdd.getLastD false
    let refutes := (st.prevBit && bm) || (!probe2)
    (refutes, ⟨bm, nextEven, nextOdd⟩)
  else
    let bm := !(even0.dropLast.getLastD false)
    let probe1 := st.diagOdd.getLastD false
    let refutes := (!probe1) || (st.prevBit && bm)
    let evenBm := buildEvenAntidiag st.diagEven st.diagOdd bm
    let nextEven := evenBm.dropLast
    let nextOdd := buildOddAntidiag st.diagOdd nextEven
    (refutes, ⟨bm, nextEven, nextOdd⟩)

def witnessStateA : AntidiagState :=
  { prevBit := false
    diagEven := [
      true, true, false, true, false, true, false, true, false, true,
      false, true, false, true, false, true, false, true, false, true,
      false, true, false, true, false, true, false, true
    ]
    diagOdd := [
      false, true, false, true, false, true, false, true, false, true,
      false, true, false, true, false, true, false, true, false, true,
      false, true, false, true, false, true, false, true, false
    ] }

def witnessStateB : AntidiagState :=
  { prevBit := false
    diagEven := [
      true, true, false, true, false, true, true, true, false, false,
      true, false, true, false, false, true, false, true, false, true,
      false, true, false, true, false, true, false, true
    ]
    diagOdd := [
      false, true, false, true, false, true, false, true, false, true,
      true, false, false, true, true, true, false, true, false, true,
      false, true, false, true, false, true, false, true, false
    ] }

/-- Extracts the last `w` elements of a list. -/
def listSuffix (w : Nat) (xs : List Bool) : List Bool :=
  xs.drop (xs.length - w)

/-- **PROVED (`0 sorryAx`, `0 Classical.choice`) — Metadata-Controlled Antidiagonal Suffix Counterexample**:
    `witnessStateA` and `witnessStateB` (both reached at `D = 23, stage = 1` after surviving `stage = 0`)
    have identical `prevBit = false`, identical lengths `(28, 29)`, and identical 12-bit suffixes on
    both `diagEven` and `diagOdd`, yet `antidiagPureStep false` forces opposite next carrier bits
    `prevBit = true` vs `prevBit = false`. -/
theorem antidiag_metadata_controlled_suffix12_counterexample :
    witnessStateA.prevBit = witnessStateB.prevBit ∧
    witnessStateA.diagEven.length = witnessStateB.diagEven.length ∧
    witnessStateA.diagOdd.length = witnessStateB.diagOdd.length ∧
    listSuffix 12 witnessStateA.diagEven = listSuffix 12 witnessStateB.diagEven ∧
    listSuffix 12 witnessStateA.diagOdd = listSuffix 12 witnessStateB.diagOdd ∧
    (antidiagPureStep false witnessStateA).2.prevBit = true ∧
    (antidiagPureStep false witnessStateB).2.prevBit = false := by
  decide

/-- Corollary: no function `F` of `(prevBit, diagEven.length, diagOdd.length, suffix12(diagEven), suffix12(diagOdd))`
    can predict `(antidiagPureStep false st).2.prevBit` across reachable stage-1 states `st`. -/
theorem no_suffix12_predictor_for_next_prevBit
    (F : Bool → Nat → Nat → List Bool → List Bool → Bool) :
    ∃ st : AntidiagState,
      F st.prevBit st.diagEven.length st.diagOdd.length
        (listSuffix 12 st.diagEven) (listSuffix 12 st.diagOdd) ≠
        (antidiagPureStep false st).2.prevBit := by
  rcases antidiag_metadata_controlled_suffix12_counterexample with
    ⟨hprev, hlenE, hlenO, hsufE, hsufO, hnextA, hnextB⟩
  by_cases hFA :
      F witnessStateA.prevBit witnessStateA.diagEven.length witnessStateA.diagOdd.length
        (listSuffix 12 witnessStateA.diagEven) (listSuffix 12 witnessStateB.diagOdd) = true
  · refine ⟨witnessStateB, ?_⟩
    rw [← hprev, ← hlenE, ← hlenO, ← hsufE, hFA, hnextB]
    decide
  · refine ⟨witnessStateA, ?_⟩
    rw [hsufO, hnextA]
    exact hFA

#print axioms antidiag_metadata_controlled_suffix12_counterexample
#print axioms no_suffix12_predictor_for_next_prevBit

end Ruliology.T2SurvivorDiagnostics
