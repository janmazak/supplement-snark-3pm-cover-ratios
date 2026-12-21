module

public import SnarkBounds.CC5DilutionColumnExtraction
public import SnarkBounds.CC5DilutionGlobalSummation
public import Cubic.Matching.External.Edmonds

@[expose] public section


namespace SnarkBounds

open Finset SimpleGraph

/-! # D5G-03: canonical four-column family (CC5 dilution)

Task: construct `Tfam` from `d5lThreeCol_extract_proved` at each active
column, and prove every premise of the conditional global summation
`D5LGlobalSummation.cc5DilutionGraph_uncovered_lower_proved` except `hunits`
(D5G-04B).

Exact premises of `cc5DilutionGraph_uncovered_lower_proved` (for reference):
- `Tfam : (b : Nat) -> b < t * x -> Fin 4 -> D5LColMasks_proved`
- `hproj`: six mask projections per `(b, hb, r)` (this file:
  `d5g03Hproj_proved`)
- `hadm`: `d5lColAdm_proved (Tfam b hb r) = true` per `(b, hb, r)` (this file:
  `d5g03Hadm_proved`)
- `hcharge`: per-column finite-charge-to-card domination (NOT proved here;
  see blocker note below)
- `hunits`: summed units-to-lower-charges estimate (D5G-04B)

This file additionally proves the two D5G-02 inputs over the same family:
- `hwFam`: `w`-bit/rung-membership identities (`d5g03HwFam_proved`),
  derived canonically from `hproj` via `d5lMaskBit_w_proved` and
  `d5lAMaskAw_rung_proved` (no private transfer needed);
- `hexactFam`: per-column exact finite-charge decomposition
  (`d5g03HexactFam_proved`), taken directly from the `d5lThreeCol_extract_proved`
  conclusion at each block column.

Blocker note (fail-fast, precise): the `hcharge` premise has no canonical
discharge inside `SnarkBounds.*` alone. It needs the private internal/lane
bit-word-to-card transfers (D5G-01I `d5gABUncov_le_charged_proved` and D5G-01L
`d5gLLaneExact_T_proved`), packaged by completed D5G-02 as `d5g02Hcharge_proved`
from exactly `hproj`/`hwFam`/`hexactFam` proved here. D5G-05 therefore closes
`hcharge` by applying D5G-02 to this file's family lemmas; only `hunits`
(D5G-04B) remains open after that.
-/

/-- Canonical column family: at active block column
`d5lBlockCol_proved x y t b r`, take the column state `T` returned by
`d5lThreeCol_extract_proved` (nested `Classical.choose` over the
`exists s0 s1 s2 T` conclusion). -/
noncomputable def d5g03Tfam_proved (x y t : Nat)
    [NeZero (cc5DilutionColumnCount x y t)]
    (hx : 0 < x) (ht : 0 < t)
    (M0 M1 M2 : Cubic.Matching.PerfectMatchingEdges (cc5DilutionGraph x y t))
    (b : Nat) (hb : b < t * x) (r : Fin 4) : D5LColMasks_proved :=
  let c := D5LGlobalSummation.d5lBlockCol_proved x y t b r.val hb r.isLt
  let hk : cc5DilutionWord x y t c = .active :=
    D5LGlobalSummation.d5lBlockCol_word_proved x y t b r.val hb r.isLt
  let h := d5lThreeCol_extract_proved x y t hx ht M0 M1 M2 c hk
  Classical.choose
    (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec h)))

/-- The family unfolds to the chosen extract witness at each block column. -/
theorem d5g03Tfam_eq_choose_proved (x y t : Nat)
    [NeZero (cc5DilutionColumnCount x y t)]
    (hx : 0 < x) (ht : 0 < t)
    (M0 M1 M2 : Cubic.Matching.PerfectMatchingEdges (cc5DilutionGraph x y t))
    (b : Nat) (hb : b < t * x) (r : Fin 4) :
    d5g03Tfam_proved x y t hx ht M0 M1 M2 b hb r =
      Classical.choose
        (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec
          (d5lThreeCol_extract_proved x y t hx ht M0 M1 M2
            (D5LGlobalSummation.d5lBlockCol_proved x y t b r.val hb r.isLt)
            (D5LGlobalSummation.d5lBlockCol_word_proved x y t b r.val hb
              r.isLt))))) := rfl

/-- `hproj` premise: the family projects to the six semantic masks at each
active block column. -/
theorem d5g03Hproj_proved (x y t : Nat)
    [NeZero (cc5DilutionColumnCount x y t)]
    (hx : 0 < x) (ht : 0 < t)
    (M0 M1 M2 : Cubic.Matching.PerfectMatchingEdges (cc5DilutionGraph x y t))
    (b : Nat) (hb : b < t * x) (r : Fin 4) :
    ((d5g03Tfam_proved x y t hx ht M0 M1 M2 b hb r).a0 =
      d5lAMask_proved x y t M0
        (D5LGlobalSummation.d5lBlockCol_proved x y t b r.val hb r.isLt)) ∧
    ((d5g03Tfam_proved x y t hx ht M0 M1 M2 b hb r).a1 =
      d5lAMask_proved x y t M1
        (D5LGlobalSummation.d5lBlockCol_proved x y t b r.val hb r.isLt)) ∧
    ((d5g03Tfam_proved x y t hx ht M0 M1 M2 b hb r).a2 =
      d5lAMask_proved x y t M2
        (D5LGlobalSummation.d5lBlockCol_proved x y t b r.val hb r.isLt)) ∧
    ((d5g03Tfam_proved x y t hx ht M0 M1 M2 b hb r).b0 =
      d5lBMask_proved x y t M0
        (D5LGlobalSummation.d5lBlockCol_proved x y t b r.val hb r.isLt)) ∧
    ((d5g03Tfam_proved x y t hx ht M0 M1 M2 b hb r).b1 =
      d5lBMask_proved x y t M1
        (D5LGlobalSummation.d5lBlockCol_proved x y t b r.val hb r.isLt)) ∧
    ((d5g03Tfam_proved x y t hx ht M0 M1 M2 b hb r).b2 =
      d5lBMask_proved x y t M2
        (D5LGlobalSummation.d5lBlockCol_proved x y t b r.val hb r.isLt)) := by
  have h := d5lThreeCol_extract_proved x y t hx ht M0 M1 M2
    (D5LGlobalSummation.d5lBlockCol_proved x y t b r.val hb r.isLt)
    (D5LGlobalSummation.d5lBlockCol_word_proved x y t b r.val hb r.isLt)
  have h1 := Classical.choose_spec h
  have h2 := Classical.choose_spec h1
  have h3 := Classical.choose_spec h2
  have hT : d5g03Tfam_proved x y t hx ht M0 M1 M2 b hb r =
      Classical.choose h3 := rfl
  rw [hT]
  have hspec := Classical.choose_spec h3
  obtain ⟨hTeq, hs0, hs1, hs2, hcompat, hadm, p0, p1, p2, p3, p4, p5,
    eA0, eA1, eA2, eB0, eB1, eB2, hexact, hrung⟩ := hspec
  exact ⟨p0, p1, p2, p3, p4, p5⟩

/-- `hadm` premise: every family column state is admissible. -/
theorem d5g03Hadm_proved (x y t : Nat)
    [NeZero (cc5DilutionColumnCount x y t)]
    (hx : 0 < x) (ht : 0 < t)
    (M0 M1 M2 : Cubic.Matching.PerfectMatchingEdges (cc5DilutionGraph x y t))
    (b : Nat) (hb : b < t * x) (r : Fin 4) :
    d5lColAdm_proved (d5g03Tfam_proved x y t hx ht M0 M1 M2 b hb r) = true := by
  have h := d5lThreeCol_extract_proved x y t hx ht M0 M1 M2
    (D5LGlobalSummation.d5lBlockCol_proved x y t b r.val hb r.isLt)
    (D5LGlobalSummation.d5lBlockCol_word_proved x y t b r.val hb r.isLt)
  have h1 := Classical.choose_spec h
  have h2 := Classical.choose_spec h1
  have h3 := Classical.choose_spec h2
  have hT : d5g03Tfam_proved x y t hx ht M0 M1 M2 b hb r =
      Classical.choose h3 := rfl
  rw [hT]
  have hspec := Classical.choose_spec h3
  obtain ⟨hTeq, hs0, hs1, hs2, hcompat, hadm, p0, p1, p2, p3, p4, p5,
    eA0, eA1, eA2, eB0, eB1, eB2, hexact, hrung⟩ := hspec
  exact hadm

/-- `hwFam` (D5G-02 input): `w`-bit/rung-membership identities at each active
block column, derived canonically from `hproj`. -/
theorem d5g03HwFam_proved (x y t : Nat)
    [NeZero (cc5DilutionColumnCount x y t)]
    (hx : 0 < x) (ht : 0 < t)
    (M0 M1 M2 : Cubic.Matching.PerfectMatchingEdges (cc5DilutionGraph x y t))
    (b : Nat) (hb : b < t * x) (r : Fin 4) :
    d5lWBit_proved (d5g03Tfam_proved x y t hx ht M0 M1 M2 b hb r).a0 =
        decide (cc5DilutionRungEdge x y t
          (D5LGlobalSummation.d5lBlockCol_proved x y t b r.val hb r.isLt) ∈
          M0.val) ∧
      d5lWBit_proved (d5g03Tfam_proved x y t hx ht M0 M1 M2 b hb r).a1 =
        decide (cc5DilutionRungEdge x y t
          (D5LGlobalSummation.d5lBlockCol_proved x y t b r.val hb r.isLt) ∈
          M1.val) ∧
      d5lWBit_proved (d5g03Tfam_proved x y t hx ht M0 M1 M2 b hb r).a2 =
        decide (cc5DilutionRungEdge x y t
          (D5LGlobalSummation.d5lBlockCol_proved x y t b r.val hb r.isLt) ∈
          M2.val) := by
  have hp := d5g03Hproj_proved x y t hx ht M0 M1 M2 b hb r
  obtain ⟨p0, p1, p2, p3, p4, p5⟩ := hp
  refine ⟨?_, ?_, ?_⟩
  · rw [p0, ← d5lMaskBit_w_proved]
    exact d5lAMaskAw_rung_proved x y t M0 _
  · rw [p1, ← d5lMaskBit_w_proved]
    exact d5lAMaskAw_rung_proved x y t M1 _
  · rw [p2, ← d5lMaskBit_w_proved]
    exact d5lAMaskAw_rung_proved x y t M2 _

/-- `hexactFam` (D5G-02 input): per-column exact finite-charge decomposition
from the extract conclusion at each active block column. Statement matches the
`hexactFam` binder of completed `d5g02Hcharge_proved`. -/
theorem d5g03HexactFam_proved (x y t : Nat)
    [NeZero (cc5DilutionColumnCount x y t)]
    (hx : 0 < x) (ht : 0 < t)
    (M0 M1 M2 : Cubic.Matching.PerfectMatchingEdges (cc5DilutionGraph x y t))
    (b : Nat) (hb : b < t * x) (r : Fin 4) :
    d5lColCharge_proved (d5g03Tfam_proved x y t hx ht M0 M1 M2 b hb r) ≤
      d5lExactInternal_proved
        (d5lABits_proved x y t M0
          (D5LGlobalSummation.d5lBlockCol_proved x y t b r.val hb r.isLt)
          (D5LGlobalSummation.d5lBlockCol_word_proved x y t b r.val hb
            r.isLt))
        (d5lABits_proved x y t M1
          (D5LGlobalSummation.d5lBlockCol_proved x y t b r.val hb r.isLt)
          (D5LGlobalSummation.d5lBlockCol_word_proved x y t b r.val hb
            r.isLt))
        (d5lABits_proved x y t M2
          (D5LGlobalSummation.d5lBlockCol_proved x y t b r.val hb r.isLt)
          (D5LGlobalSummation.d5lBlockCol_word_proved x y t b r.val hb
            r.isLt)) +
      (d5lExactInternal_proved
        (d5lBBits_proved x y t M0
          (D5LGlobalSummation.d5lBlockCol_proved x y t b r.val hb r.isLt)
          (D5LGlobalSummation.d5lBlockCol_word_proved x y t b r.val hb
            r.isLt))
        (d5lBBits_proved x y t M1
          (D5LGlobalSummation.d5lBlockCol_proved x y t b r.val hb r.isLt)
          (D5LGlobalSummation.d5lBlockCol_word_proved x y t b r.val hb
            r.isLt))
        (d5lBBits_proved x y t M2
          (D5LGlobalSummation.d5lBlockCol_proved x y t b r.val hb r.isLt)
          (D5LGlobalSummation.d5lBlockCol_word_proved x y t b r.val hb
            r.isLt)) +
      (d5lExactRung_proved
        (d5lWBit_proved (d5g03Tfam_proved x y t hx ht M0 M1 M2 b hb r).a0)
        (d5lWBit_proved (d5g03Tfam_proved x y t hx ht M0 M1 M2 b hb r).a1)
        (d5lWBit_proved (d5g03Tfam_proved x y t hx ht M0 M1 M2 b hb r).a2) +
        connectorCost (((outputLane4
          (d5g03Tfam_proved x y t hx ht M0 M1 M2 b hb r).a0
          (d5g03Tfam_proved x y t hx ht M0 M1 M2 b hb r).b0).toNat +
          16 * (outputLane4
            (d5g03Tfam_proved x y t hx ht M0 M1 M2 b hb r).a1
            (d5g03Tfam_proved x y t hx ht M0 M1 M2 b hb r).b1).toNat +
          256 * (outputLane4
            (d5g03Tfam_proved x y t hx ht M0 M1 M2 b hb r).a2
            (d5g03Tfam_proved x y t hx ht M0 M1 M2 b hb r).b2).toNat).toUInt32))) := by
  have h := d5lThreeCol_extract_proved x y t hx ht M0 M1 M2
    (D5LGlobalSummation.d5lBlockCol_proved x y t b r.val hb r.isLt)
    (D5LGlobalSummation.d5lBlockCol_word_proved x y t b r.val hb r.isLt)
  have h1 := Classical.choose_spec h
  have h2 := Classical.choose_spec h1
  have h3 := Classical.choose_spec h2
  have hT : d5g03Tfam_proved x y t hx ht M0 M1 M2 b hb r =
      Classical.choose h3 := rfl
  rw [hT]
  have hspec := Classical.choose_spec h3
  obtain ⟨hTeq, hs0, hs1, hs2, hcompat, hadm, p0, p1, p2, p3, p4, p5,
    eA0, eA1, eA2, eB0, eB1, eB2, hexact, hrung⟩ := hspec
  exact hexact

/-- Per-block assembly: every family block is compatible, carries
`22 <= units`, and its lower charge is the four column charges. Feeds
`d5lFamBlock_compat_units_proved` with this file's `hproj`/`hadm`, so
D5G-05 can instantiate the conditional summation directly. -/
theorem d5g03FamBlock_proved (x y t : Nat)
    [NeZero (cc5DilutionColumnCount x y t)]
    (hx : 0 < x) (ht : 0 < t)
    (M0 M1 M2 : Cubic.Matching.PerfectMatchingEdges (cc5DilutionGraph x y t))
    (b : Fin (t * x)) :
    d5lBlockCompat_proved
        (D5LGlobalSummation.d5lFamBlock_proved x y t
          (d5g03Tfam_proved x y t hx ht M0 M1 M2) b) = true ∧
      (22 : Int) ≤ d5lBlockUnits_proved
        (D5LGlobalSummation.d5lFamBlock_proved x y t
          (d5g03Tfam_proved x y t hx ht M0 M1 M2) b) ∧
      d5lBlockLower_proved
        (D5LGlobalSummation.d5lFamBlock_proved x y t
          (d5g03Tfam_proved x y t hx ht M0 M1 M2) b) =
        d5lColCharge_proved
          (d5g03Tfam_proved x y t hx ht M0 M1 M2 b.val b.isLt ⟨0, by omega⟩) +
        d5lColCharge_proved
          (d5g03Tfam_proved x y t hx ht M0 M1 M2 b.val b.isLt ⟨1, by omega⟩) +
        d5lColCharge_proved
          (d5g03Tfam_proved x y t hx ht M0 M1 M2 b.val b.isLt ⟨2, by omega⟩) +
        d5lColCharge_proved
          (d5g03Tfam_proved x y t hx ht M0 M1 M2 b.val b.isLt ⟨3, by omega⟩) := by
  apply D5LGlobalSummation.d5lFamBlock_compat_units_proved x y t M0 M1 M2
  · intro b hb r
    exact d5g03Hproj_proved x y t hx ht M0 M1 M2 b hb r
  · intro b hb r
    exact d5g03Hadm_proved x y t hx ht M0 M1 M2 b hb r








end SnarkBounds
