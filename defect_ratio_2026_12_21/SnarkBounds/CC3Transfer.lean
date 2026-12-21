module

public import SnarkBounds.AlternatingWordConnectivity
public import SnarkBounds.CC3Glue
public import SnarkBounds.PetersenExpansion
public import Cubic.Connectivity
public import Cubic.Matching.External.Edmonds

@[expose] public section


/-!
# The macro-pair transfer and gluing layer for cyclic connectivity 3

This file is the graph-theoretic transfer for `lem:tbrrtransfer` in
`an earlier extended-results draft`.  `TransferTBRR.lean` owns the finite tables and their
potential certificate; `ColumnWordGraph.lean` owns the explicit graph,
restriction, seam, and charged-edge partition.  The declarations below expose
only the remaining macro-pair summation and attaining-matching proofs.
-/

namespace SnarkBounds

abbrev LocalMatchingTriple :=
  LocalMatching × LocalMatching × LocalMatching

def emptyLocalMatching : LocalMatching := ⟨0, 0⟩

def emptyLocalMatchingTriple : LocalMatchingTriple :=
  (emptyLocalMatching, emptyLocalMatching, emptyLocalMatching)

def tbWitnessPair : LocalMatchingTriple × LocalMatchingTriple :=
  tbWitnessTriple.getD (emptyLocalMatchingTriple, emptyLocalMatchingTriple)

def rrWitnessPair : LocalMatchingTriple × LocalMatchingTriple :=
  rrWitnessTriple.getD (emptyLocalMatchingTriple, emptyLocalMatchingTriple)

def LocalMatchingPairSpec (P Q : LocalPole) (target : Nat)
    (w : LocalMatchingTriple × LocalMatchingTriple) : Prop :=
  let left := w.1
  let right := w.2
  left.1 ∈ enumerateLocal P ∧
    left.2.1 ∈ enumerateLocal P ∧
    left.2.2 ∈ enumerateLocal P ∧
    right.1 ∈ enumerateLocal Q ∧
    right.2.1 ∈ enumerateLocal Q ∧
    right.2.2 ∈ enumerateLocal Q ∧
    (LocalBoundaryState left.1 left.2.1 left.2.2).1 = 9 ∧
    (LocalBoundaryState left.1 left.2.1 left.2.2).2 =
      (LocalBoundaryState right.1 right.2.1 right.2.2).1 ∧
    (LocalBoundaryState right.1 right.2.1 right.2.2).2 = 9 ∧
    localCoverage left.1 left.2.1 left.2.2 +
      localCoverage right.1 right.2.1 right.2.2 = target

instance localMatchingPairSpecDecidable (P Q : LocalPole) (target : Nat)
    (w : LocalMatchingTriple × LocalMatchingTriple) :
    Decidable (LocalMatchingPairSpec P Q target w) := by
  unfold LocalMatchingPairSpec
  infer_instance

/-- Mathematical interface to the executable witness search for a `TB` pair. -/
theorem tbWitnessTriple_spec :
    LocalMatchingPairSpec tPole bPole 24 tbWitnessPair := by
  decide +kernel

/-- Mathematical interface to the executable witness search for an `RR` pair. -/
theorem rrWitnessTriple_spec :
    LocalMatchingPairSpec rPole rPole 6 rrWitnessPair := by
  decide +kernel

def macroPairCount (a c r : Nat) : Nat := r * (a + c)

def macroPairFirst (a c r : Nat) (j : Fin (macroPairCount a c r)) :
    Fin (macroColumnCount a c r) :=
  ⟨2 * j.val, by
    have hj : j.val < r * a + r * c := by
      simpa [macroPairCount, Nat.mul_add] using j.isLt
    simp only [macroColumnCount, Nat.mul_add]
    omega⟩

def macroPairSecond (a c r : Nat) (j : Fin (macroPairCount a c r)) :
    Fin (macroColumnCount a c r) :=
  ⟨2 * j.val + 1, by
    have hj : j.val < r * a + r * c := by
      simpa [macroPairCount, Nat.mul_add] using j.isLt
    simp only [macroColumnCount, Nat.mul_add]
    omega⟩

lemma macroWord_pairFirst (a c r : Nat) (j : Fin (macroPairCount a c r)) :
    macroWord a c r (macroPairFirst a c r j) =
      if j.val < r * a then .T else .R := by
  by_cases h : j.val < r * a
  · have h2 : 2 * j.val < 2 * r * a := by
      rw [show 2 * r * a = 2 * (r * a) by ring]
      omega
    simp [macroWord, macroPairFirst, h, h2]
  · have h2 : ¬2 * j.val < 2 * r * a := by
      rw [show 2 * r * a = 2 * (r * a) by ring]
      omega
    simp [macroWord, macroPairFirst, h, h2]

lemma macroWord_pairSecond (a c r : Nat) (j : Fin (macroPairCount a c r)) :
    macroWord a c r (macroPairSecond a c r j) =
      if j.val < r * a then .B else .R := by
  by_cases h : j.val < r * a
  · have h2 : 2 * j.val + 1 < 2 * r * a := by
      rw [show 2 * r * a = 2 * (r * a) by ring]
      omega
    simp [macroWord, macroPairSecond, h, h2]
  · have h2 : ¬2 * j.val + 1 < 2 * r * a := by
      rw [show 2 * r * a = 2 * (r * a) by ring]
      omega
    simp [macroWord, macroPairSecond, h, h2]

lemma macroPairFirst_next (a c r : Nat) [NeZero (macroColumnCount a c r)]
    (j : Fin (macroPairCount a c r)) :
    finNextOf (macroColumnCount a c r) (macroPairFirst a c r j) =
      macroPairSecond a c r j := by
  apply Fin.ext
  simp only [finNextOf, macroPairFirst, macroPairSecond]
  rw [Nat.mod_eq_of_lt]
  exact (macroPairSecond a c r j).isLt

/-- Pair/lane coordinates enumerate the macro word in its natural order. -/
def macroPairColumnEquiv (a c r : Nat) :
    Fin (macroPairCount a c r) × Fin 2 ≃ Fin (macroColumnCount a c r) :=
  finProdFinEquiv.trans (finCongr (by
    dsimp [macroPairCount, macroColumnCount]
    ring))

@[simp] lemma macroPairColumnEquiv_zero (a c r : Nat)
    (j : Fin (macroPairCount a c r)) :
    macroPairColumnEquiv a c r (j, 0) = macroPairFirst a c r j := by
  apply Fin.ext
  simp [macroPairColumnEquiv, macroPairFirst, finProdFinEquiv]

@[simp] lemma macroPairColumnEquiv_one (a c r : Nat)
    (j : Fin (macroPairCount a c r)) :
    macroPairColumnEquiv a c r (j, 1) = macroPairSecond a c r j := by
  apply Fin.ext
  simp [macroPairColumnEquiv, macroPairSecond, finProdFinEquiv]
  omega

lemma macroPairSecond_next (a c r : Nat)
    [NeZero (macroColumnCount a c r)] [NeZero (macroPairCount a c r)]
    (j : Fin (macroPairCount a c r)) :
    finNextOf (macroColumnCount a c r) (macroPairSecond a c r j) =
      macroPairFirst a c r (finNextOf (macroPairCount a c r) j) := by
  apply Fin.ext
  simp only [finNextOf, macroPairSecond, macroPairFirst]
  have hcount : macroColumnCount a c r = 2 * macroPairCount a c r := by
    dsimp [macroColumnCount, macroPairCount]
    ring
  rw [hcount]
  have hnum : 2 * j.val + 1 + 1 = 2 * (j.val + 1) := by omega
  rw [hnum, Nat.mul_mod_mul_left]

def macroPairIsActive (a r : Nat) (j : Nat) : Bool :=
  j < r * a

def macroPairTransfer (a r : Nat) (j : Nat) (s t : Fin 64) : Option Int :=
  if macroPairIsActive a r j then d_TB s t else d_RR s t

structure MacroPairTransition where
  leftState : Fin 64
  rightState : Fin 64
  coverage : Nat

def macroWordRestrictedPair (a c r : Nat)
    [NeZero (macroColumnCount a c r)]
    (M1 M2 M3 : Cubic.Matching.PerfectMatchingEdges (circularWordGraph (macroWord a c r)))
    (j : Fin (macroPairCount a c r)) : MacroPairTransition :=
  let i0 := macroPairFirst a c r j
  let i1 := macroPairSecond a c r j
  let q0 := restrictedColumnState (macroWord a c r) M1 M2 M3 i0
  let q1 := restrictedColumnState (macroWord a c r) M1 M2 M3 i1
  ⟨q0.1, q1.2,
    localCoverageFinset (localPoleOfColumn (macroWord a c r i0))
        (restrictPerfectMatchingToColumn (macroWord a c r) M1 i0)
        (restrictPerfectMatchingToColumn (macroWord a c r) M2 i0)
        (restrictPerfectMatchingToColumn (macroWord a c r) M3 i0) +
      localCoverageFinset (localPoleOfColumn (macroWord a c r i1))
        (restrictPerfectMatchingToColumn (macroWord a c r) M1 i1)
        (restrictPerfectMatchingToColumn (macroWord a c r) M2 i1)
        (restrictPerfectMatchingToColumn (macroWord a c r) M3 i1)⟩

theorem macroWord_restricted_pair_transfer_bound (a c r : Nat)
    [NeZero (macroColumnCount a c r)] (hn : 3 ≤ macroColumnCount a c r)
    (M1 M2 M3 : Cubic.Matching.PerfectMatchingEdges (circularWordGraph (macroWord a c r)))
    (j : Fin (macroPairCount a c r)) :
    ∃ z : Int,
      macroPairTransfer a r j.val
          (macroWordRestrictedPair a c r M1 M2 M3 j).leftState
          (macroWordRestrictedPair a c r M1 M2 M3 j).rightState = some z ∧
      (macroWordRestrictedPair a c r M1 M2 M3 j).coverage ≤ z := by
  let i0 := macroPairFirst a c r j
  let i1 := macroPairSecond a c r j
  let m10 := restrictPerfectMatchingToColumn (macroWord a c r) M1 i0
  let m20 := restrictPerfectMatchingToColumn (macroWord a c r) M2 i0
  let m30 := restrictPerfectMatchingToColumn (macroWord a c r) M3 i0
  let m11 := restrictPerfectMatchingToColumn (macroWord a c r) M1 i1
  let m21 := restrictPerfectMatchingToColumn (macroWord a c r) M2 i1
  let m31 := restrictPerfectMatchingToColumn (macroWord a c r) M3 i1
  have hc (M : Cubic.Matching.PerfectMatchingEdges (circularWordGraph (macroWord a c r)))
      (i : Fin (macroColumnCount a c r)) :
      restrictPerfectMatchingToColumn (macroWord a c r) M i ∈
        enumerateLocal (localPoleOfColumn (macroWord a c r i)) := by
    have h := canonical_restriction_mem_enumerateLocal
      (macroWord a c r) hn M i
    rwa [restriction_eq_canonical] at h
  have hseam :
      (LocalBoundaryState m10 m20 m30).2 =
        (LocalBoundaryState m11 m21 m31).1 := by
    have h := restrictedColumnState_seam (macroWord a c r) M1 M2 M3 i0
    rw [macroPairFirst_next a c r j] at h
    exact h
  by_cases ha : j.val < r * a
  · have hw0 : macroWord a c r i0 = .T := by
      simpa [i0, ha] using macroWord_pairFirst a c r j
    have hw1 : macroWord a c r i1 = .B := by
      simpa [i1, ha] using macroWord_pairSecond a c r j
    have hm10 : m10 ∈ enumerateLocal tPole := by simpa [m10, hw0, localPoleOfColumn] using hc M1 i0
    have hm20 : m20 ∈ enumerateLocal tPole := by simpa [m20, hw0, localPoleOfColumn] using hc M2 i0
    have hm30 : m30 ∈ enumerateLocal tPole := by simpa [m30, hw0, localPoleOfColumn] using hc M3 i0
    have hm11 : m11 ∈ enumerateLocal bPole := by simpa [m11, hw1, localPoleOfColumn] using hc M1 i1
    have hm21 : m21 ∈ enumerateLocal bPole := by simpa [m21, hw1, localPoleOfColumn] using hc M2 i1
    have hm31 : m31 ∈ enumerateLocal bPole := by simpa [m31, hw1, localPoleOfColumn] using hc M3 i1
    obtain ⟨z, hz, hle⟩ := d_TB_bounds_enumerated_pair
      m10 m20 m30 m11 m21 m31 hm10 hm20 hm30 hm11 hm21 hm31 hseam
    have hcov0 := tPole_coverage_reflection m10 m20 m30 hm10 hm20 hm30
    have hcov1 := bPole_coverage_reflection m11 m21 m31 hm11 hm21 hm31
    refine ⟨z, ?_, ?_⟩
    · simpa [macroPairTransfer, macroPairIsActive, ha,
        macroWordRestrictedPair, i0, i1, m10, m20, m30, m11, m21, m31,
        restrictedColumnState]
        using hz
    · simpa [macroWordRestrictedPair, i0, i1, m10, m20, m30, m11, m21,
        m31, hw0, hw1, hcov0, hcov1, localPoleOfColumn] using hle
  · have hw0 : macroWord a c r i0 = .R := by
      simpa [i0, ha] using macroWord_pairFirst a c r j
    have hw1 : macroWord a c r i1 = .R := by
      simpa [i1, ha] using macroWord_pairSecond a c r j
    have hm10 : m10 ∈ enumerateLocal rPole := by simpa [m10, hw0, localPoleOfColumn] using hc M1 i0
    have hm20 : m20 ∈ enumerateLocal rPole := by simpa [m20, hw0, localPoleOfColumn] using hc M2 i0
    have hm30 : m30 ∈ enumerateLocal rPole := by simpa [m30, hw0, localPoleOfColumn] using hc M3 i0
    have hm11 : m11 ∈ enumerateLocal rPole := by simpa [m11, hw1, localPoleOfColumn] using hc M1 i1
    have hm21 : m21 ∈ enumerateLocal rPole := by simpa [m21, hw1, localPoleOfColumn] using hc M2 i1
    have hm31 : m31 ∈ enumerateLocal rPole := by simpa [m31, hw1, localPoleOfColumn] using hc M3 i1
    obtain ⟨z, hz, hle⟩ := d_RR_bounds_enumerated_pair
      m10 m20 m30 m11 m21 m31 hm10 hm20 hm30 hm11 hm21 hm31 hseam
    have hcov0 := rPole_coverage_reflection m10 m20 m30 hm10 hm20 hm30
    have hcov1 := rPole_coverage_reflection m11 m21 m31 hm11 hm21 hm31
    refine ⟨z, ?_, ?_⟩
    · simpa [macroPairTransfer, macroPairIsActive, ha,
        macroWordRestrictedPair, i0, i1, m10, m20, m30, m11, m21, m31,
        restrictedColumnState]
        using hz
    · simpa [macroWordRestrictedPair, i0, i1, m10, m20, m30, m11, m21,
        m31, hw0, hw1, hcov0, hcov1, localPoleOfColumn] using hle

/-- Each restricted macro-pair determines a defined entry of its reflected
transfer table. -/
theorem macroWord_restricted_pair_mem_transfer (a c r : Nat)
    [NeZero (macroColumnCount a c r)] (hn : 3 ≤ macroColumnCount a c r)
    (M1 M2 M3 : Cubic.Matching.PerfectMatchingEdges (circularWordGraph (macroWord a c r)))
    (j : Fin (macroPairCount a c r)) :
    ∃ z : Int,
      macroPairTransfer a r j.val
          (macroWordRestrictedPair a c r M1 M2 M3 j).leftState
          (macroWordRestrictedPair a c r M1 M2 M3 j).rightState = some z := by
  obtain ⟨z, hz, _⟩ :=
    macroWord_restricted_pair_transfer_bound a c r hn M1 M2 M3 j
  exact ⟨z, hz⟩

/-- The charged coverage of a restricted macro-pair is at most the value of
the corresponding reflected transfer entry. -/
theorem macroWord_pair_coverage_le_transfer (a c r : Nat)
    [NeZero (macroColumnCount a c r)] (hn : 3 ≤ macroColumnCount a c r)
    (M1 M2 M3 : Cubic.Matching.PerfectMatchingEdges (circularWordGraph (macroWord a c r)))
    (j : Fin (macroPairCount a c r)) (z : Int)
    (hz : macroPairTransfer a r j.val
          (macroWordRestrictedPair a c r M1 M2 M3 j).leftState
          (macroWordRestrictedPair a c r M1 M2 M3 j).rightState = some z) :
    (macroWordRestrictedPair a c r M1 M2 M3 j).coverage ≤ z := by
  obtain ⟨z', hz', hle⟩ :=
    macroWord_restricted_pair_transfer_bound a c r hn M1 M2 M3 j
  rw [hz] at hz'
  cases hz'
  exact hle

/-- The table potential bounds one restricted macro-pair. -/
theorem macroWord_pair_potential_bound (a c r : Nat)
    [NeZero (macroColumnCount a c r)] (hn : 3 ≤ macroColumnCount a c r)
    (M1 M2 M3 : Cubic.Matching.PerfectMatchingEdges (circularWordGraph (macroWord a c r)))
    (j : Fin (macroPairCount a c r)) :
    (macroWordRestrictedPair a c r M1 M2 M3 j).coverage ≤
      (if macroPairIsActive a r j.val then 24 else 6) +
        tbrrStateCorrection
          (macroWordRestrictedPair a c r M1 M2 M3 j).rightState -
        tbrrStateCorrection
          (macroWordRestrictedPair a c r M1 M2 M3 j).leftState := by
  obtain ⟨z, hz, hcov⟩ :=
    macroWord_restricted_pair_transfer_bound a c r hn M1 M2 M3 j
  by_cases ha : j.val < r * a
  · have hz' : d_TB
        (macroWordRestrictedPair a c r M1 M2 M3 j).leftState
        (macroWordRestrictedPair a c r M1 M2 M3 j).rightState = some z := by
      simpa [macroPairTransfer, macroPairIsActive, ha] using hz
    have hb := tbrr_transfer_tb_bound
      (macroWordRestrictedPair a c r M1 M2 M3 j).leftState
      (macroWordRestrictedPair a c r M1 M2 M3 j).rightState
    rw [hz'] at hb
    change z ≤ _ at hb
    simpa [macroPairIsActive, ha] using hcov.trans hb
  · have hz' : d_RR
        (macroWordRestrictedPair a c r M1 M2 M3 j).leftState
        (macroWordRestrictedPair a c r M1 M2 M3 j).rightState = some z := by
      simpa [macroPairTransfer, macroPairIsActive, ha] using hz
    have hb := tbrr_transfer_rr_bound
      (macroWordRestrictedPair a c r M1 M2 M3 j).leftState
      (macroWordRestrictedPair a c r M1 M2 M3 j).rightState
    rw [hz'] at hb
    change z ≤ _ at hb
    simpa [macroPairIsActive, ha] using hcov.trans hb

/-- Arbitrary three perfect matchings cover at most the transfer bound. -/
theorem macroWord_coverage_upper (a c r : Nat) (hac : 0 < a + c)
    (hr : 0 < r) (hN : 0 < macroColumnCount a c r)
    (h4 : 4 ≤ macroColumnCount a c r)
    (M1 M2 M3 : Cubic.Matching.PerfectMatchingEdges (macroWordGraph a c r hN)) :
    (M1.val ∪ M2.val ∪ M3.val).card ≤ r * (24 * a + 6 * c) := by
  let : NeZero (macroColumnCount a c r) := ⟨Nat.ne_of_gt hN⟩
  have hpairPos : 0 < macroPairCount a c r := by
    dsimp [macroPairCount]
    exact Nat.mul_pos hr hac
  let : NeZero (macroPairCount a c r) := ⟨Nat.ne_of_gt hpairPos⟩
  let f (i : Fin (macroColumnCount a c r)) : Nat :=
    localCoverageFinset (localPoleOfColumn (macroWord a c r i))
      (restrictPerfectMatchingToColumn (macroWord a c r) M1 i)
      (restrictPerfectMatchingToColumn (macroWord a c r) M2 i)
      (restrictPerfectMatchingToColumn (macroWord a c r) M3 i)
  have hglobal : (M1.val ∪ M2.val ∪ M3.val).card =
      ∑ i : Fin (macroColumnCount a c r), f i := by
    simpa [macroWordGraph, f] using
      global_covered3Card_eq_sum_localCoverageFinset
        (macroWord a c r) (by omega) M1 M2 M3
  have hpairSum : (∑ i : Fin (macroColumnCount a c r), f i) =
      ∑ j : Fin (macroPairCount a c r),
        (macroWordRestrictedPair a c r M1 M2 M3 j).coverage := by
    rw [← Equiv.sum_comp (macroPairColumnEquiv a c r) f,
      Fintype.sum_prod_type]
    apply Finset.sum_congr rfl
    intro j _hj
    rw [show (∑ lane : Fin 2, f (macroPairColumnEquiv a c r (j, lane))) =
        f (macroPairFirst a c r j) + f (macroPairSecond a c r j) by
      rw [Fin.sum_univ_two]
      simp]
    rfl
  have hstate (j : Fin (macroPairCount a c r)) :
      (macroWordRestrictedPair a c r M1 M2 M3 j).rightState =
        (macroWordRestrictedPair a c r M1 M2 M3
          (finNextOf (macroPairCount a c r) j)).leftState := by
    have hs := restrictedColumnState_seam (macroWord a c r) M1 M2 M3
      (macroPairSecond a c r j)
    rw [macroPairSecond_next a c r j] at hs
    exact hs
  have hstep (j : Fin (macroPairCount a c r)) :
      ((macroWordRestrictedPair a c r M1 M2 M3 j).coverage : Int) ≤
        (if macroPairIsActive a r j.val then 24 else 6) +
          tbrrStateCorrection
            ((macroWordRestrictedPair a c r M1 M2 M3
              (finNextOf (macroPairCount a c r) j)).leftState) -
          tbrrStateCorrection
            ((macroWordRestrictedPair a c r M1 M2 M3 j).leftState) := by
    simpa [hstate j] using
      macroWord_pair_potential_bound a c r (by omega) M1 M2 M3 j
  have hle := Finset.sum_le_sum fun j (_hj : j ∈ (Finset.univ :
      Finset (Fin (macroPairCount a c r)))) => hstep j
  have htel := telescoping_potential_sum tbrrStateCorrection
    (macroPairCount a c r)
    (fun j => (macroWordRestrictedPair a c r M1 M2 M3 j).leftState)
  have htel' :
      (∑ j : Fin (macroPairCount a c r),
        (tbrrStateCorrection
            ((macroWordRestrictedPair a c r M1 M2 M3
              (finNextOf (macroPairCount a c r) j)).leftState) -
          tbrrStateCorrection
            ((macroWordRestrictedPair a c r M1 M2 M3 j).leftState))) = 0 := by
    simpa [finNextOf, finNext] using htel
  have hpot :
      (∑ j : Fin (macroPairCount a c r),
          tbrrStateCorrection
            ((macroWordRestrictedPair a c r M1 M2 M3
              (finNextOf (macroPairCount a c r) j)).leftState)) -
        (∑ j : Fin (macroPairCount a c r),
          tbrrStateCorrection
            ((macroWordRestrictedPair a c r M1 M2 M3 j).leftState)) = 0 := by
    rw [← Finset.sum_sub_distrib]
    exact htel'
  have hbaseNat :
      (∑ j : Fin (macroPairCount a c r),
        if macroPairIsActive a r j.val then 24 else 6) =
          r * a * 24 + r * c * 6 := by
    have hK : r * a ≤ macroPairCount a c r := by
      dsimp [macroPairCount]
      nlinarith
    simpa [macroPairIsActive, macroPairCount, Nat.mul_add] using
      sum_fin_prefix (macroPairCount a c r) (r * a) 24 6 hK
  rw [hglobal, hpairSum]
  have hle' :
      ((∑ j : Fin (macroPairCount a c r),
        (macroWordRestrictedPair a c r M1 M2 M3 j).coverage : Nat) : Int) ≤
        (r * a * 24 + r * c * 6 : Nat) := by
    calc
      _ = ∑ j : Fin (macroPairCount a c r),
          ((macroWordRestrictedPair a c r M1 M2 M3 j).coverage : Int) := by simp
      _ ≤ ∑ j : Fin (macroPairCount a c r),
          ((if macroPairIsActive a r j.val then 24 else 6) +
            tbrrStateCorrection
              ((macroWordRestrictedPair a c r M1 M2 M3
                (finNextOf (macroPairCount a c r) j)).leftState) -
            tbrrStateCorrection
              ((macroWordRestrictedPair a c r M1 M2 M3 j).leftState)) := hle
      _ = ∑ j : Fin (macroPairCount a c r),
          (if macroPairIsActive a r j.val then 24 else 6 : Int) := by
            rw [Finset.sum_sub_distrib, Finset.sum_add_distrib]
            calc
              _ = (∑ j : Fin (macroPairCount a c r),
                    (if macroPairIsActive a r j.val then 24 else 6 : Int)) +
                  ((∑ j : Fin (macroPairCount a c r),
                      tbrrStateCorrection
                        ((macroWordRestrictedPair a c r M1 M2 M3
                          (finNextOf (macroPairCount a c r) j)).leftState)) -
                    (∑ j : Fin (macroPairCount a c r),
                      tbrrStateCorrection
                        ((macroWordRestrictedPair a c r M1 M2 M3 j).leftState))) := by
                    ring
              _ = _ := by rw [hpot]; simp
      _ = (r * a * 24 + r * c * 6 : Nat) := by
            exact_mod_cast hbaseNat
  have hnat :
      (∑ j : Fin (macroPairCount a c r),
        (macroWordRestrictedPair a c r M1 M2 M3 j).coverage) ≤
          r * a * 24 + r * c * 6 := by
    exact_mod_cast hle'
  convert hnat using 1; ring

def macroWordTightLocalTriples (a r : Nat) (j : Nat) :
    LocalMatchingTriple × LocalMatchingTriple :=
  if macroPairIsActive a r j then tbWitnessPair else rrWitnessPair

/-- The selected pair witnesses are locally perfect, seam-compatible, and
tight for the appropriate transfer entry. -/
theorem macroWord_tight_local_triples (a c r : Nat)
    (j : Fin (macroPairCount a c r)) :
    if macroPairIsActive a r j.val then
      LocalMatchingPairSpec tPole bPole 24
        (macroWordTightLocalTriples a r j.val)
    else
      LocalMatchingPairSpec rPole rPole 6
        (macroWordTightLocalTriples a r j.val) := by
  by_cases h : macroPairIsActive a r j.val
  · simp only [macroWordTightLocalTriples, h, ite_true]
    exact tbWitnessTriple_spec
  · simp only [macroWordTightLocalTriples, h]
    exact rrWitnessTriple_spec

def localMatchingTripleGet (w : LocalMatchingTriple) (k : Fin 3) :
    LocalMatching :=
  if k.val = 0 then w.1 else if k.val = 1 then w.2.1 else w.2.2

@[simp] lemma localMatchingTripleGet_zero (w : LocalMatchingTriple) :
    localMatchingTripleGet w 0 = w.1 := by
  simp [localMatchingTripleGet]

@[simp] lemma localMatchingTripleGet_one (w : LocalMatchingTriple) :
    localMatchingTripleGet w 1 = w.2.1 := by
  simp [localMatchingTripleGet]

@[simp] lemma localMatchingTripleGet_two (w : LocalMatchingTriple) :
    localMatchingTripleGet w 2 = w.2.2 := by
  simp [localMatchingTripleGet]


/-- Realize one of the three compatible local matchings on every macro-pair. -/
def macroWord_gluedMatchingEdges (a c r : Nat)
    (hN : 0 < macroColumnCount a c r) (k : Fin 3) :
    Finset (Sym2 (WordVertex (macroWord a c r))) := by
  letI : NeZero (macroColumnCount a c r) := ⟨Nat.ne_of_gt hN⟩
  exact Finset.univ.biUnion fun j : Fin (macroPairCount a c r) =>
    let w := macroWordTightLocalTriples a r j.val
    realizedLocalMatchingEdges (macroWord a c r) (macroPairFirst a c r j)
        (localMatchingTripleGet w.1 k) ∪
      realizedLocalMatchingEdges (macroWord a c r) (macroPairSecond a c r j)
        (localMatchingTripleGet w.2 k)

/-! ### The column-indexed adapter -/

/-- Realize one of the three compatible local matchings on every macro-pair,
indexed by individual columns through the pair/lane equivalence. -/
def macroWordLocalMatching (a c r : Nat) (k : Fin 3)
    (i : Fin (macroColumnCount a c r)) : LocalMatching :=
  let p := (macroPairColumnEquiv a c r).symm i
  let w := macroWordTightLocalTriples a r p.1.val
  if p.2.val = 0 then localMatchingTripleGet w.1 k
  else localMatchingTripleGet w.2 k

@[simp] lemma macroWordLocalMatching_first (a c r : Nat) (k : Fin 3)
    (j : Fin (macroPairCount a c r)) :
    macroWordLocalMatching a c r k (macroPairFirst a c r j) =
      localMatchingTripleGet (macroWordTightLocalTriples a r j.val).1 k := by
  dsimp [macroWordLocalMatching]
  rw [show (macroPairColumnEquiv a c r).symm (macroPairFirst a c r j) = (j, 0) by
    rw [← macroPairColumnEquiv_zero, Equiv.symm_apply_apply]]
  simp

@[simp] lemma macroWordLocalMatching_second (a c r : Nat) (k : Fin 3)
    (j : Fin (macroPairCount a c r)) :
    macroWordLocalMatching a c r k (macroPairSecond a c r j) =
      localMatchingTripleGet (macroWordTightLocalTriples a r j.val).2 k := by
  dsimp [macroWordLocalMatching]
  rw [show (macroPairColumnEquiv a c r).symm (macroPairSecond a c r j) = (j, 1) by
    rw [← macroPairColumnEquiv_one, Equiv.symm_apply_apply]]
  simp


/-! ### Seam facts for the concrete witnesses -/

lemma withinSeam_tb (k : Fin 3) (lane : Fin 2) :
    bitAt (localMatchingTripleGet tbWitnessPair.1 k).boundaryMask
        (rightStubBit lane).val =
      bitAt (localMatchingTripleGet tbWitnessPair.2 k).boundaryMask
        (leftStubBit lane).val := by
  fin_cases k <;> fin_cases lane <;> decide +kernel

lemma withinSeam_rr (k : Fin 3) (lane : Fin 2) :
    bitAt (localMatchingTripleGet rrWitnessPair.1 k).boundaryMask
        (rightStubBit lane).val =
      bitAt (localMatchingTripleGet rrWitnessPair.2 k).boundaryMask
        (leftStubBit lane).val := by
  fin_cases k <;> fin_cases lane <;> decide +kernel

lemma boundarySeam_tb_tb (k : Fin 3) (lane : Fin 2) :
    bitAt (localMatchingTripleGet tbWitnessPair.2 k).boundaryMask
        (rightStubBit lane).val =
      bitAt (localMatchingTripleGet tbWitnessPair.1 k).boundaryMask
        (leftStubBit lane).val := by
  fin_cases k <;> fin_cases lane <;> decide +kernel

lemma boundarySeam_tb_rr (k : Fin 3) (lane : Fin 2) :
    bitAt (localMatchingTripleGet tbWitnessPair.2 k).boundaryMask
        (rightStubBit lane).val =
      bitAt (localMatchingTripleGet rrWitnessPair.1 k).boundaryMask
        (leftStubBit lane).val := by
  fin_cases k <;> fin_cases lane <;> decide +kernel

lemma boundarySeam_rr_tb (k : Fin 3) (lane : Fin 2) :
    bitAt (localMatchingTripleGet rrWitnessPair.2 k).boundaryMask
        (rightStubBit lane).val =
      bitAt (localMatchingTripleGet tbWitnessPair.1 k).boundaryMask
        (leftStubBit lane).val := by
  fin_cases k <;> fin_cases lane <;> decide +kernel

lemma boundarySeam_rr_rr (k : Fin 3) (lane : Fin 2) :
    bitAt (localMatchingTripleGet rrWitnessPair.2 k).boundaryMask
        (rightStubBit lane).val =
      bitAt (localMatchingTripleGet rrWitnessPair.1 k).boundaryMask
        (leftStubBit lane).val := by
  fin_cases k <;> fin_cases lane <;> decide +kernel

/-- Every macro column is the first or second column of some macro-pair. -/
theorem macroPairColumnEquiv_surjective (a c r : Nat)
    (i : Fin (macroColumnCount a c r)) :
    ∃ j : Fin (macroPairCount a c r),
      i = macroPairFirst a c r j ∨ i = macroPairSecond a c r j := by
  have key : forall p : Fin (macroPairCount a c r) × Fin 2,
      macroPairColumnEquiv a c r p = macroPairFirst a c r p.1 ∨
        macroPairColumnEquiv a c r p = macroPairSecond a c r p.1 := by
    rintro ⟨j, l⟩
    have hval : l.val = 0 ∨ l.val = 1 := by omega
    rcases hval with hval | hval
    · left
      have hl : l = (0 : Fin 2) := Fin.ext hval
      rw [hl]
      exact macroPairColumnEquiv_zero a c r j
    · right
      have hl : l = (1 : Fin 2) := Fin.ext hval
      rw [hl]
      exact macroPairColumnEquiv_one a c r j
  refine ⟨((macroPairColumnEquiv a c r).symm i).1, ?_⟩
  have h := key ((macroPairColumnEquiv a c r).symm i)
  rw [Equiv.apply_symm_apply (macroPairColumnEquiv a c r) i] at h
  exact h

@[simp] lemma macroWordTightLocalTriples_eq (a r : Nat) (j : Nat) :
    macroWordTightLocalTriples a r j =
      if macroPairIsActive a r j then tbWitnessPair else rrWitnessPair := rfl

/-- Seam from the left column of pair `j` to its right column. -/
lemma macroWordLocalMatching_seam_first (a c r : Nat) (k : Fin 3)
    (j : Fin (macroPairCount a c r)) (lane : Fin 2) :
    bitAt (macroWordLocalMatching a c r k (macroPairFirst a c r j)).boundaryMask
        (rightStubBit lane).val =
      bitAt (macroWordLocalMatching a c r k (macroPairSecond a c r j)).boundaryMask
        (leftStubBit lane).val := by
  rw [macroWordLocalMatching_first, macroWordLocalMatching_second,
    macroWordTightLocalTriples_eq]
  by_cases h : macroPairIsActive a r j.val = true
  · rw [ite_eq_left h]
    exact withinSeam_tb k lane
  · rw [ite_eq_right h]
    exact withinSeam_rr k lane

/-- Seam from the right column of pair `j` to the left column of its
successor; the four activity combinations are all finite computations. -/
lemma macroWordLocalMatching_seam_second (a c r : Nat) (k : Fin 3)
    [NeZero (macroPairCount a c r)]
    (j : Fin (macroPairCount a c r)) (lane : Fin 2) :
    bitAt (macroWordLocalMatching a c r k (macroPairSecond a c r j)).boundaryMask
        (rightStubBit lane).val =
      bitAt (macroWordLocalMatching a c r k
          (macroPairFirst a c r (finNextOf (macroPairCount a c r) j))).boundaryMask
        (leftStubBit lane).val := by
  simp only [macroWordLocalMatching_second, macroWordLocalMatching_first,
    macroWordTightLocalTriples_eq]
  by_cases h1 : macroPairIsActive a r j.val = true
  · by_cases h2 : macroPairIsActive a r (finNextOf (macroPairCount a c r) j).val = true
    · rw [ite_eq_left h1]
      rw [ite_eq_left h2]
      exact boundarySeam_tb_tb k lane
    · rw [ite_eq_left h1]
      rw [ite_eq_right h2]
      exact boundarySeam_tb_rr k lane
  · by_cases h2 : macroPairIsActive a r (finNextOf (macroPairCount a c r) j).val = true
    · rw [ite_eq_right h1]
      rw [ite_eq_left h2]
      exact boundarySeam_rr_tb k lane
    · rw [ite_eq_right h1]
      rw [ite_eq_right h2]
      exact boundarySeam_rr_rr k lane

/-- The adapter is seam-compatible for every colour. -/
theorem macroWordLocalMatching_seamCompatible (a c r : Nat) (k : Fin 3)
    [NeZero (macroColumnCount a c r)] [NeZero (macroPairCount a c r)] :
    LocalMatchingSeamCompatible (macroWordLocalMatching a c r k) := by
  intro i lane
  obtain ⟨j, hi⟩ := macroPairColumnEquiv_surjective a c r i
  rcases hi with hi | hi
  · subst hi
    rw [macroPairFirst_next a c r j]
    exact macroWordLocalMatching_seam_first a c r k j lane
  · subst hi
    rw [macroPairSecond_next a c r j]
    exact macroWordLocalMatching_seam_second a c r k j lane


/-! ### Witness memberships and coverage -/

theorem tbWitnessPair_parts :
    tbWitnessPair.1.1 ∈ enumerateLocal tPole ∧
    tbWitnessPair.1.2.1 ∈ enumerateLocal tPole ∧
    tbWitnessPair.1.2.2 ∈ enumerateLocal tPole ∧
    tbWitnessPair.2.1 ∈ enumerateLocal bPole ∧
    tbWitnessPair.2.2.1 ∈ enumerateLocal bPole ∧
    tbWitnessPair.2.2.2 ∈ enumerateLocal bPole ∧
    localCoverage tbWitnessPair.1.1 tbWitnessPair.1.2.1 tbWitnessPair.1.2.2 +
        localCoverage tbWitnessPair.2.1 tbWitnessPair.2.2.1 tbWitnessPair.2.2.2 =
      24 := by
  decide +kernel

theorem rrWitnessPair_parts :
    rrWitnessPair.1.1 ∈ enumerateLocal rPole ∧
    rrWitnessPair.1.2.1 ∈ enumerateLocal rPole ∧
    rrWitnessPair.1.2.2 ∈ enumerateLocal rPole ∧
    rrWitnessPair.2.1 ∈ enumerateLocal rPole ∧
    rrWitnessPair.2.2.1 ∈ enumerateLocal rPole ∧
    rrWitnessPair.2.2.2 ∈ enumerateLocal rPole ∧
    localCoverage rrWitnessPair.1.1 rrWitnessPair.1.2.1 rrWitnessPair.1.2.2 +
        localCoverage rrWitnessPair.2.1 rrWitnessPair.2.2.1 rrWitnessPair.2.2.2 =
      6 := by
  decide +kernel

/-! ### Local perfectness of the adapter -/

theorem macroWordLocalMatching_localPerfect (a c r : Nat) (k : Fin 3)
    (i : Fin (macroColumnCount a c r)) :
    IsLocalPerfectMatching (localPoleOfColumn (macroWord a c r i))
      (macroWordLocalMatching a c r k i) := by
  obtain ⟨j, hi⟩ := macroPairColumnEquiv_surjective a c r i
  rcases hi with hi | hi
  · subst hi
    rw [macroWordLocalMatching_first]
    by_cases h : macroPairIsActive a r j.val = true
    · rw [macroWordTightLocalTriples_eq, ite_eq_left h,
        macroWord_pairFirst a c r j, ite_eq_left (by simpa [macroPairIsActive] using h)]
      simp only [localPoleOfColumn]
      obtain ⟨m1, m2, m3, _, _, _, _⟩ := tbWitnessPair_parts
      fin_cases k
      · exact tPole_matching_sound _ m1
      · exact tPole_matching_sound _ m2
      · exact tPole_matching_sound _ m3
    · rw [macroWordTightLocalTriples_eq, ite_eq_right h,
        macroWord_pairFirst a c r j, ite_eq_right (by simpa [macroPairIsActive] using h)]
      simp only [localPoleOfColumn]
      obtain ⟨m1, m2, m3, m4, m5, m6, _⟩ := rrWitnessPair_parts
      fin_cases k
      all_goals exact rPole_matching_sound _ (by assumption)
  · subst hi
    rw [macroWordLocalMatching_second]
    by_cases h : macroPairIsActive a r j.val = true
    · rw [macroWordTightLocalTriples_eq, ite_eq_left h,
        macroWord_pairSecond a c r j, ite_eq_left (by simpa [macroPairIsActive] using h)]
      simp only [localPoleOfColumn]
      obtain ⟨_, _, _, m4, m5, m6, _⟩ := tbWitnessPair_parts
      fin_cases k
      · exact bPole_matching_sound _ m4
      · exact bPole_matching_sound _ m5
      · exact bPole_matching_sound _ m6
    · rw [macroWordTightLocalTriples_eq, ite_eq_right h,
        macroWord_pairSecond a c r j, ite_eq_right (by simpa [macroPairIsActive] using h)]
      simp only [localPoleOfColumn]
      obtain ⟨m1, m2, m3, m4, m5, m6, _⟩ := rrWitnessPair_parts
      fin_cases k
      all_goals exact rPole_matching_sound _ (by assumption)


/-! ### The glued edge set equality and global perfectness -/

/-- Restricting the glued matching to one column reproduces the realized
local edge set used by `macroWord_gluedMatchingEdges`. -/
theorem macroWordLocalMatching_realized_first (a c r : Nat) (k : Fin 3)
    [NeZero (macroColumnCount a c r)] (j : Fin (macroPairCount a c r)) :
    realizedLocalMatchingEdges (macroWord a c r) (macroPairFirst a c r j)
        (macroWordLocalMatching a c r k (macroPairFirst a c r j)) =
      realizedLocalMatchingEdges (macroWord a c r) (macroPairFirst a c r j)
        (localMatchingTripleGet (macroWordTightLocalTriples a r j.val).1 k) := by
  rw [macroWordLocalMatching_first]

theorem macroWordLocalMatching_realized_second (a c r : Nat) (k : Fin 3)
    [NeZero (macroColumnCount a c r)] (j : Fin (macroPairCount a c r)) :
    realizedLocalMatchingEdges (macroWord a c r) (macroPairSecond a c r j)
        (macroWordLocalMatching a c r k (macroPairSecond a c r j)) =
      realizedLocalMatchingEdges (macroWord a c r) (macroPairSecond a c r j)
        (localMatchingTripleGet (macroWordTightLocalTriples a r j.val).2 k) := by
  rw [macroWordLocalMatching_second]

theorem macroWord_gluedMatchingEdges_eq_glueEdgeSet (a c r : Nat)
    (hN : 0 < macroColumnCount a c r) (k : Fin 3)
    [NeZero (macroColumnCount a c r)] :
    macroWord_gluedMatchingEdges a c r hN k =
      glueEdgeSet (macroWord a c r) (macroWordLocalMatching a c r) k := by
  ext e
  constructor
  · intro he
    obtain ⟨j, -, hj⟩ := Finset.mem_biUnion.mp he
    rcases Finset.mem_union.mp hj with hj | hj
    · refine Finset.mem_biUnion.mpr ⟨macroPairFirst a c r j,
        Finset.mem_univ _, ?_⟩
      rw [macroWordLocalMatching_realized_first a c r k j]
      exact hj
    · refine Finset.mem_biUnion.mpr ⟨macroPairSecond a c r j,
        Finset.mem_univ _, ?_⟩
      rw [macroWordLocalMatching_realized_second a c r k j]
      exact hj
  · intro hi
    obtain ⟨i, -, hi⟩ := Finset.mem_biUnion.mp hi
    obtain ⟨j, hsplit⟩ := macroPairColumnEquiv_surjective a c r i
    rcases hsplit with hsplit | hsplit
    · subst hsplit
      rw [macroWordLocalMatching_realized_first a c r k j] at hi
      exact Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ _,
        Finset.mem_union_left _ hi⟩
    · subst hsplit
      rw [macroWordLocalMatching_realized_second a c r k j] at hi
      exact Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ _,
        Finset.mem_union_right _ hi⟩


theorem macroWord_gluedMatchingEdges_isPerfectMatching (a c r : Nat)
    (hac : 0 < a + c) (hr : 0 < r)
    (hN : 0 < macroColumnCount a c r)
    (h4 : 4 ≤ macroColumnCount a c r) (k : Fin 3) :
    Cubic.Matching.IsPerfectMatchingEdges (macroWordGraph a c r hN) (macroWord_gluedMatchingEdges a c r hN k) := by
  let : NeZero (macroColumnCount a c r) := ⟨Nat.ne_of_gt hN⟩
  have hpairPos : 0 < macroPairCount a c r := Nat.mul_pos hr hac
  let : NeZero (macroPairCount a c r) := ⟨Nat.ne_of_gt hpairPos⟩
  rw [macroWord_gluedMatchingEdges_eq_glueEdgeSet a c r hN k]
  exact edgeSetIsPerfectMatching_of_local_restrictions (macroWord a c r) (by omega) _
    (glueEdgeSet_subset_edgeFinset (macroWord a c r) (by omega)
      (macroWordLocalMatching a c r) k)
    (fun i => glueEdgeSet_restrict_isLocalPerfectMatching (macroWord a c r)
      (by omega) (macroWordLocalMatching a c r)
      (fun k i => macroWordLocalMatching_localPerfect a c r k i)
      (fun k => macroWordLocalMatching_seamCompatible a c r k) k i)


/-! ### Per-pair coverage and the attaining triple -/

theorem macroPairColumn_coverage_sum (a c r : Nat)
    (j : Fin (macroPairCount a c r)) :
    (∑ lane : Fin 2,
        localCoverageFinset
          (localPoleOfColumn (macroWord a c r (macroPairColumnEquiv a c r (j, lane))))
          (macroWordLocalMatching a c r 0 (macroPairColumnEquiv a c r (j, lane)))
          (macroWordLocalMatching a c r 1 (macroPairColumnEquiv a c r (j, lane)))
          (macroWordLocalMatching a c r 2 (macroPairColumnEquiv a c r (j, lane)))) =
      if macroPairIsActive a r j.val then 24 else 6 := by
  by_cases h : macroPairIsActive a r j.val = true
  · rw [ite_eq_left h, Fin.sum_univ_two]
    simp only [macroPairColumnEquiv_zero, macroPairColumnEquiv_one,
      macroWordLocalMatching_first, macroWordLocalMatching_second,
      macroWordTightLocalTriples_eq, ite_eq_left h,
      localMatchingTripleGet_zero, localMatchingTripleGet_one,
      localMatchingTripleGet_two,
      macroWord_pairFirst a c r j,

      macroWord_pairSecond a c r j,
      ite_eq_left (show j.val < r * a from by simpa [macroPairIsActive] using h),
      localPoleOfColumn]
    obtain ⟨m1, m2, m3, m4, m5, m6, hcov⟩ := tbWitnessPair_parts
    rw [(tPole_coverage_reflection _ _ _ m1 m2 m3).symm,
      (bPole_coverage_reflection _ _ _ m4 m5 m6).symm]
    exact hcov
  · rw [ite_eq_right h, Fin.sum_univ_two]
    simp only [macroPairColumnEquiv_zero, macroPairColumnEquiv_one,
      macroWordLocalMatching_first, macroWordLocalMatching_second,
      macroWordTightLocalTriples_eq, ite_eq_right h,
      localMatchingTripleGet_zero, localMatchingTripleGet_one,
      localMatchingTripleGet_two,
      macroWord_pairFirst a c r j,

      macroWord_pairSecond a c r j,
      ite_eq_right (show ¬(j.val < r * a) from by simpa [macroPairIsActive] using h),
      localPoleOfColumn]
    obtain ⟨m1, m2, m3, m4, m5, m6, hcov⟩ := rrWitnessPair_parts
    rw [(rPole_coverage_reflection _ _ _ m1 m2 m3).symm,
      (rPole_coverage_reflection _ _ _ m4 m5 m6).symm]
    exact hcov

def macroWordAttainingMatching (a c r : Nat) (hac : 0 < a + c)
    (hr : 0 < r) (hN : 0 < macroColumnCount a c r)
    (h4 : 4 ≤ macroColumnCount a c r) (k : Fin 3) :
    Cubic.Matching.PerfectMatchingEdges (macroWordGraph a c r hN) :=
  ⟨macroWord_gluedMatchingEdges a c r hN k,
    macroWord_gluedMatchingEdges_isPerfectMatching a c r hac hr hN h4 k⟩

theorem macroWord_attaining_matchings (a c r : Nat) (hac : 0 < a + c)
    (hr : 0 < r) (hN : 0 < macroColumnCount a c r)
    (h4 : 4 ≤ macroColumnCount a c r) :
    let M0 := macroWordAttainingMatching a c r hac hr hN h4 0
    let M1 := macroWordAttainingMatching a c r hac hr hN h4 1
    let M2 := macroWordAttainingMatching a c r hac hr hN h4 2
    (M0.val ∪ M1.val ∪ M2.val).card = r * (24 * a + 6 * c) := by
  let : NeZero (macroColumnCount a c r) := ⟨Nat.ne_of_gt hN⟩
  have h3 : 3 ≤ macroColumnCount a c r := by omega
  have hK : r * a ≤ macroPairCount a c r := by
    dsimp [macroPairCount]
    nlinarith
  have hbaseNat : (∑ j : Fin (macroPairCount a c r),
      if macroPairIsActive a r j.val then 24 else 6) =
        r * a * 24 + r * c * 6 := by
    simpa [macroPairIsActive, macroPairCount, Nat.mul_add] using
      sum_fin_prefix (macroPairCount a c r) (r * a) 24 6 hK
  have hcard : ((macroWord_gluedMatchingEdges a c r hN 0 ∪
      macroWord_gluedMatchingEdges a c r hN 1 ∪
      macroWord_gluedMatchingEdges a c r hN 2)).card = r * (24 * a + 6 * c) := by
    rw [macroWord_gluedMatchingEdges_eq_glueEdgeSet a c r hN 0,
      macroWord_gluedMatchingEdges_eq_glueEdgeSet a c r hN 1,
      macroWord_gluedMatchingEdges_eq_glueEdgeSet a c r hN 2,
      glueEdgeSet_covered3Card (macroWord a c r) h3 (macroWordLocalMatching a c r),
      ← Equiv.sum_comp (macroPairColumnEquiv a c r)
        (fun i => localCoverageFinset (localPoleOfColumn (macroWord a c r i))
          (macroWordLocalMatching a c r 0 i) (macroWordLocalMatching a c r 1 i)
          (macroWordLocalMatching a c r 2 i)),
      Fintype.sum_prod_type]
    rw [Finset.sum_congr rfl (fun j (_ : j ∈ Finset.univ) =>
      macroPairColumn_coverage_sum a c r j)]
    rw [hbaseNat]
    ring
  show ((macroWord_gluedMatchingEdges a c r hN 0 ∪
      macroWord_gluedMatchingEdges a c r hN 1 ∪
      macroWord_gluedMatchingEdges a c r hN 2)).card = r * (24 * a + 6 * c)
  exact hcard

theorem macroWordGraph_maxCovered_three (a c r : Nat) (hac : 0 < a + c)
    (hr : 0 < r) (hN : 0 < macroColumnCount a c r)
    (h4 : 4 ≤ macroColumnCount a c r) :
    MaxCoveredThreeEq (macroWordGraph a c r hN)
      (r * (24 * a + 6 * c)) := by
  let M0 := macroWordAttainingMatching a c r hac hr hN h4 0
  let M1 := macroWordAttainingMatching a c r hac hr hN h4 1
  let M2 := macroWordAttainingMatching a c r hac hr hN h4 2
  let : Nonempty (Cubic.Matching.PerfectMatchingEdges (macroWordGraph a c r hN)) := ⟨M0⟩
  refine ⟨M0, Nat.le_antisymm ?_ ?_⟩
  · exact maxCovered_three_le_of_all (macroWordGraph a c r hN)
      (r * (24 * a + 6 * c))
      (macroWord_coverage_upper a c r hac hr hN h4)
  · apply maxCovered_three_ge_of_witness (macroWordGraph a c r hN)
      (r * (24 * a + 6 * c)) M0 M1 M2
    exact Nat.le_of_eq
      (macroWord_attaining_matchings a c r hac hr hN h4).symm

/-- Exact coverage of the alternating endpoint family, transported from the
macro-word transfer theorem through the explicit word isomorphism. -/
theorem alternatingWordGraph_maxCovered_three (n : Nat) (hn2 : 2 ≤ n) (hn : 0 < n) :
    MaxCoveredThreeEq (alternatingWordGraph n hn) (24 * n) := by
  let : NeZero (2 * n) := ⟨by omega⟩
  have hN : 0 < macroColumnCount n 0 1 := by
    dsimp [macroColumnCount]
    omega
  let : NeZero (macroColumnCount n 0 1) := ⟨Nat.ne_of_gt hN⟩
  have hsource : MaxCoveredThreeEq (macroWordGraph n 0 1 hN) (24 * n) := by
    simpa using macroWordGraph_maxCovered_three n 0 1 hn (by decide) hN
      (by dsimp [macroColumnCount]; omega)
  let W' : Fin (2 * n) → ColumnKind :=
    fun i => macroWord n 0 1 ⟨i.val, by dsimp [macroColumnCount]; omega⟩
  have hcount : 2 * n = macroColumnCount n 0 1 := by
    dsimp [macroColumnCount]
    omega
  have hWcast : W' = fun i : Fin (2 * n) =>
      macroWord n 0 1 (Fin.cast hcount i) := by
    funext i
    congr 1
  have hidx : circularWordGraph W' ≃g circularWordGraph (macroWord n 0 1) :=
    (circularWordGraphIsoOfEq hWcast).trans
      (circularWordGraphIsoOfFinEq hcount (macroWord n 0 1))
  have hiso : circularWordGraph (alternatingWord n) ≃g circularWordGraph W' :=
    circularWordGraphIsoOfEq
      (by simpa [W'] using alternatingWord_eq_macroWord n)
  have htotal : alternatingWordGraph n hn ≃g macroWordGraph n 0 1 hN := by
    simpa [alternatingWordGraph, macroWordGraph] using hiso.trans hidx
  exact maxCovered_three_eq_of_iso _ _ htotal.symm _ hsource

/-- The alternating endpoint graph is a snark. Coverage is supplied by the
macro-word transfer layer, while connectivity and bridgelessness use the
general cubic cyclic-connectivity lemmas in `Cubic.Connectivity`. -/
theorem alternatingWordGraph_snark (n : Nat) (hn : 2 ≤ n) (hn_pos : 0 < n) :
    IsSnark (alternatingWordGraph n hn_pos) := by
  dsimp [IsSnark]
  have hCubic := alternatingWordGraph_cubic n hn_pos
  have hCC3 := alternatingWordGraph_cyclicallyExactlyThree n hn hn_pos
  have hCov := alternatingWordGraph_maxCovered_three n hn hn_pos
  have hE := alternatingWord_size_of_cubic n hn_pos hCubic
  obtain ⟨M0, hM0⟩ := hCov
  refine ⟨?_, hCubic, ?_, ⟨M0, ?_⟩⟩
  · let : Nonempty (WordVertex (alternatingWord n)) :=
      ⟨⟨⟨0, by omega⟩, ordinaryTop (alternatingWord n ⟨0, by omega⟩)⟩⟩
    exact SimpleGraph.connected_of_cubic_of_cyclicallyAtLeast_three _
      ((SimpleGraph.isCubic_iff_incident_card_eq_three _).2 hCubic) hCC3.1
  · exact SimpleGraph.hasNoBridge_of_cubic_of_cyclicallyAtLeast_three _
      ((SimpleGraph.isCubic_iff_incident_card_eq_three _).2 hCubic) hCC3.1
  · rw [hM0, hE]
    omega

end SnarkBounds
