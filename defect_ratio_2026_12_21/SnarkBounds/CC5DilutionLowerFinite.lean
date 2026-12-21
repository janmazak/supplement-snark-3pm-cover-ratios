module

public import SnarkBounds.CC5TransferTables
public import SnarkBounds.CC5PackedCheckAll
public import SnarkBounds.CC5DilutionLowerFinite.RowValid0
public import SnarkBounds.CC5DilutionLowerFinite.RowValid1
public import SnarkBounds.CC5DilutionLowerFinite.RowValid2
public import SnarkBounds.CC5DilutionLowerFinite.RowValid3

@[expose] public section


namespace SnarkBounds

open Finset SimpleGraph

/-! # D5L-03: finite active-block state and charge table

An active dilution column carries two D-pole sides (A and B), one rung
edge (the two w terminals), and four outgoing lane edges. A perfect
matching restricted to one active column is recorded, per matching, as:

- the internal A matching edges (35-bit row into `certMatchingEdgeBits`),
- the internal B matching edges (same table),
- the rung selection (forced by the two w exposure bits),
- four outgoing lane bits (`outputLane4` of the two exposure masks),
- four incoming lane bits (`inputLane4` of the two exposure masks).

Exact incidence is the pole validity predicate `isDPoleMatchingValid`:
every nonterminal vertex has internal degree exactly one, and every
terminal vertex has internal degree exactly one unless its exposure bit
is set (bit order u = 0, v = 1, w = 2, x = 3, y = 4, see
`certTerminalBitIndex`; bit set means matched externally).

The local uncovered charge of one active column has four parts that
mirror the charged-column partition (`cc5D5LChargedCol_proved`): internal
A edges, internal B edges, the rung, and the four outgoing lanes. The
lower charge used here replaces each internal part by the profile cost
table (`certProfileCostData` via `profileStateIndex`); the rung and lane
parts are exact counts of untaken edges. The internal replacement is
justified by the packed row-triple check (`internalBlock`, kernel-checked
in chunks; see `SnarkBounds.CC5PackedCheckAll`); the rung and lane
coincidences hold by construction since each terminal has a unique
external edge.

Seam sharing: lane boundaries between consecutive columns carry a
potential (`certTransferPotential` over the 12-bit packing
`certBoundary12Pack`). A four-column block is assigned its four lower
charges plus half the potential drop across its two outer seams. The
outer seam values are shared with the neighbouring blocks, so the seam
terms telescope when blocks are summed. The closed per-column check
below verifies `11 <= 2 * charge + potSrc - potDst` over all
w-consistent mask pools; summing four chained columns gives 44 doubled
units, i.e. 22 units per active four-column block.

This task never cites the canonical uncovered lower bound, its defect
wrapper, or any attaining construction.
-/

/-! ## Single matching state -/

/-- Finite state of one matching restricted to an active column and its
lane interfaces: row indices into the 146-row pole table for the two
sides, the rung selection, and the recorded 4-bit incoming/outgoing
lane interfaces. -/
structure D5LSingle_proved where
  aRow : Fin 146
  bRow : Fin 146
  rung : Bool
  inLane : Nat
  outLane : Nat
  deriving DecidableEq, Repr

/-- Exposure mask of the A side. -/
def d5lSingleAMask_proved (s : D5LSingle_proved) : UInt32 :=
  certMatchingMasks.getD s.aRow.val 0

/-- Exposure mask of the B side. -/
def d5lSingleBMask_proved (s : D5LSingle_proved) : UInt32 :=
  certMatchingMasks.getD s.bRow.val 0

/-- Internal A matching edges as a 35-bit row (bit order `certEdgePairs`). -/
def d5lSingleAEdgeBits_proved (s : D5LSingle_proved) : UInt64 :=
  certMatchingEdgeBits.getD s.aRow.val 0

/-- Internal B matching edges as a 35-bit row. -/
def d5lSingleBEdgeBits_proved (s : D5LSingle_proved) : UInt64 :=
  certMatchingEdgeBits.getD s.bRow.val 0

/-- The w exposure bit of a mask: true means the w terminal is matched
externally (through the rung). -/
def d5lWBit_proved (m : UInt32) : Bool :=
  ((m >>> 2) &&& 1) == 1

/-- Admissibility of a single state: lane interfaces in range,
w-consistency of the two sides, rung selection matching the two w bits,
and lane interfaces agreeing with the mask projections. Row validity
(exact incidence) is inherited from the 146-row table
(`d5lRowValid_proved`). -/
def d5lSingleAdm_proved (s : D5LSingle_proved) : Bool :=
  decide (s.inLane < 16 ∧ s.outLane < 16 ∧
    d5lWBit_proved (d5lSingleAMask_proved s) =
      d5lWBit_proved (d5lSingleBMask_proved s) ∧
    s.rung = (d5lWBit_proved (d5lSingleAMask_proved s) &&
      d5lWBit_proved (d5lSingleBMask_proved s)) ∧
    s.outLane = (outputLane4 (d5lSingleAMask_proved s)
      (d5lSingleBMask_proved s)).toNat ∧
    s.inLane = (inputLane4 (d5lSingleAMask_proved s)
      (d5lSingleBMask_proved s)).toNat)

/-- Admissibility unfolds to the six component conditions. -/
theorem d5lSingleAdm_iff_proved (s : D5LSingle_proved) :
    d5lSingleAdm_proved s = true ↔
      s.inLane < 16 ∧ s.outLane < 16 ∧
      d5lWBit_proved (d5lSingleAMask_proved s) =
        d5lWBit_proved (d5lSingleBMask_proved s) ∧
      s.rung = (d5lWBit_proved (d5lSingleAMask_proved s) &&
        d5lWBit_proved (d5lSingleBMask_proved s)) ∧
      s.outLane = (outputLane4 (d5lSingleAMask_proved s)
        (d5lSingleBMask_proved s)).toNat ∧
    s.inLane = (inputLane4 (d5lSingleAMask_proved s)
      (d5lSingleBMask_proved s)).toNat := by
  rw [d5lSingleAdm_proved, decide_eq_true_eq]

/-! ## Mask enumeration: the 16 exposure masks and 128 single pairs -/

/-- The 16 exposure masks with odd terminal-exposure parity: every row
of the 146-row table carries one of them. -/
def d5lMaskList_proved : List UInt32 :=
  [1, 2, 4, 7, 8, 11, 13, 14, 16, 19, 21, 22, 25, 26, 28, 31]

/-- The w-class pools, matching the canonical `oddMasksW0`/`oddMasksW1`. -/
def d5lWPool_proved : Bool → List UInt32
  | false => [1, 2, 8, 11, 16, 19, 25, 26]
  | true => [4, 7, 13, 14, 21, 22, 28, 31]

/-- The pools agree with the canonical w-class arrays. -/
theorem d5lWPoolCorr_proved :
    d5lWPool_proved false = oddMasksW0.toList ∧
    d5lWPool_proved true = oddMasksW1.toList := by
  decide +kernel

/- The 16 masks are exactly the 5-bit masks with odd terminal-exposure
parity (1, 2, 4, 7, 8, 11, 13, 14, 16, 19, 21, 22, 25, 26, 28, 31 all
have odd popcount); the enumeration above is verified sound and
complete below. -/

/-- Every boolean lies in the two-element pool index list. -/
theorem d5lBoolMem_proved (b : Bool) : b ∈ [false, true] := by
  cases b <;> simp

/-- Every listed mask lies in the pool of its w bit. -/
theorem d5lPoolMem_proved :
    ∀ m ∈ d5lMaskList_proved, m ∈ d5lWPool_proved (d5lWBit_proved m) := by
  decide +kernel

/-- The 128 w-consistent single mask pairs: the enumeration of
admissible singles at mask level. -/
def d5lSingleMasks_proved : List (UInt32 × UInt32) :=
  [(1, 1), (1, 2), (1, 8), (1, 11), (1, 16), (1, 19), (1, 25), (1, 26),
   (2, 1), (2, 2), (2, 8), (2, 11), (2, 16), (2, 19), (2, 25), (2, 26),
   (4, 4), (4, 7), (4, 13), (4, 14), (4, 21), (4, 22), (4, 28), (4, 31),
   (7, 4), (7, 7), (7, 13), (7, 14), (7, 21), (7, 22), (7, 28), (7, 31),
   (8, 1), (8, 2), (8, 8), (8, 11), (8, 16), (8, 19), (8, 25), (8, 26),
   (11, 1), (11, 2), (11, 8), (11, 11), (11, 16), (11, 19), (11, 25), (11, 26),
   (13, 4), (13, 7), (13, 13), (13, 14), (13, 21), (13, 22), (13, 28), (13, 31),
   (14, 4), (14, 7), (14, 13), (14, 14), (14, 21), (14, 22), (14, 28), (14, 31),
   (16, 1), (16, 2), (16, 8), (16, 11), (16, 16), (16, 19), (16, 25), (16, 26),
   (19, 1), (19, 2), (19, 8), (19, 11), (19, 16), (19, 19), (19, 25), (19, 26),
   (21, 4), (21, 7), (21, 13), (21, 14), (21, 21), (21, 22), (21, 28), (21, 31),
   (22, 4), (22, 7), (22, 13), (22, 14), (22, 21), (22, 22), (22, 28), (22, 31),
   (25, 1), (25, 2), (25, 8), (25, 11), (25, 16), (25, 19), (25, 25), (25, 26),
   (26, 1), (26, 2), (26, 8), (26, 11), (26, 16), (26, 19), (26, 25), (26, 26),
   (28, 4), (28, 7), (28, 13), (28, 14), (28, 21), (28, 22), (28, 28), (28, 31),
   (31, 4), (31, 7), (31, 13), (31, 14), (31, 21), (31, 22), (31, 28), (31, 31)]

theorem d5lSingleMasks_length_proved :
    d5lSingleMasks_proved.length = 128 := by decide +kernel

/-- Soundness: every listed pair is w-consistent. -/
theorem d5lSingleMasks_sound_proved :
    ∀ p ∈ d5lSingleMasks_proved,
      d5lWBit_proved p.1 = d5lWBit_proved p.2 := by
  decide +kernel

/-- Completeness: every w-consistent pair of listed masks is listed. -/
theorem d5lSingleMasks_complete_proved :
    ∀ a ∈ d5lMaskList_proved, ∀ b ∈ d5lMaskList_proved,
      d5lWBit_proved a = d5lWBit_proved b → (a, b) ∈ d5lSingleMasks_proved := by
  decide +kernel

/-! ## Row validity: exact incidence for all 146 rows -/

/-- Every table row is exactly incident: internal vertices have degree
one, terminals have degree one unless exposed. -/
theorem d5lRowValid_proved (i : Fin 146) :
    isDPoleMatchingValid (certMatchingEdgeBits.getD i.val 0)
      (certMatchingMasks.getD i.val 0) = true := by
  rcases (show (0 ≤ i.val ∧ i.val < 37) ∨ (37 ≤ i.val ∧ i.val < 74) ∨
      (74 ≤ i.val ∧ i.val < 111) ∨ (111 ≤ i.val ∧ i.val < 146) by omega) with
    ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact d5lRowValidBlock0 i h1 h2
  · exact d5lRowValidBlock1 i h1 h2
  · exact d5lRowValidBlock2 i h1 h2
  · exact d5lRowValidBlock3 i h1 h2

/-- An admissible single inherits exact incidence on both sides. -/
theorem d5lSingleIncidence_proved (s : D5LSingle_proved) :
    isDPoleMatchingValid (d5lSingleAEdgeBits_proved s)
      (d5lSingleAMask_proved s) = true ∧
    isDPoleMatchingValid (d5lSingleBEdgeBits_proved s)
      (d5lSingleBMask_proved s) = true :=
  ⟨d5lRowValid_proved s.aRow, d5lRowValid_proved s.bRow⟩

/-! ## Compatible triples and column states -/

/-- Compatibility of three singles in one column: joint admissibility.
Distinct global matchings are independent inside a column; lane chaining
across columns is handled at block level. -/
def d5lTripleCompat_proved :
    D5LSingle_proved → D5LSingle_proved → D5LSingle_proved → Bool
  | s0, s1, s2 => d5lSingleAdm_proved s0 && d5lSingleAdm_proved s1 &&
    d5lSingleAdm_proved s2

/-- Column mask triple: the exposure masks of the three matchings on
both sides. -/
structure D5LColMasks_proved where
  a0 : UInt32
  a1 : UInt32
  a2 : UInt32
  b0 : UInt32
  b1 : UInt32
  b2 : UInt32
  deriving DecidableEq, Repr

/-- The mask triple projected from three singles. -/
def d5lTripleColMasks_proved :
    D5LSingle_proved → D5LSingle_proved → D5LSingle_proved →
      D5LColMasks_proved
  | s0, s1, s2 =>
    { a0 := d5lSingleAMask_proved s0, a1 := d5lSingleAMask_proved s1,
      a2 := d5lSingleAMask_proved s2, b0 := d5lSingleBMask_proved s0,
      b1 := d5lSingleBMask_proved s1, b2 := d5lSingleBMask_proved s2 }

/-- Column admissibility: all six masks listed, w-consistency per
matching (the rung joins the two w terminals). -/
def d5lColAdm_proved (c : D5LColMasks_proved) : Bool :=
  decide (c.a0 ∈ d5lMaskList_proved ∧ c.a1 ∈ d5lMaskList_proved ∧
    c.a2 ∈ d5lMaskList_proved ∧ c.b0 ∈ d5lMaskList_proved ∧
    c.b1 ∈ d5lMaskList_proved ∧ c.b2 ∈ d5lMaskList_proved ∧
    d5lWBit_proved c.a0 = d5lWBit_proved c.b0 ∧
    d5lWBit_proved c.a1 = d5lWBit_proved c.b1 ∧
    d5lWBit_proved c.a2 = d5lWBit_proved c.b2)

/-! ## Local charge: lower charge, seam states, potential -/

/-- Lower charge of one active column: profile costs on both sides plus
the exact rung and outgoing-lane uncovered counts. -/
def d5lColCharge_proved (c : D5LColMasks_proved) : Nat :=
  (certProfileCostData.getD (profileStateIndex c.a0 c.a1 c.a2) 0).toNat +
  (certProfileCostData.getD (profileStateIndex c.b0 c.b1 c.b2) 0).toNat +
  (if d5lWBit_proved c.a0 || d5lWBit_proved c.a1 || d5lWBit_proved c.a2
    then 0 else 1) +
  connectorCost ((outputLane4 c.a0 c.b0).toNat +
    16 * (outputLane4 c.a1 c.b1).toNat +
    256 * (outputLane4 c.a2 c.b2).toNat).toUInt32

/-- Incoming seam nibbles of one column triple. -/
def d5lColInNib_proved (c : D5LColMasks_proved) (j : Nat) : Nat :=
  match j with
  | 0 => (inputLane4 c.a0 c.b0).toNat
  | 1 => (inputLane4 c.a1 c.b1).toNat
  | _ => (inputLane4 c.a2 c.b2).toNat

/-- Outgoing seam nibbles of one column triple. -/
def d5lColOutNib_proved (c : D5LColMasks_proved) (j : Nat) : Nat :=
  match j with
  | 0 => (outputLane4 c.a0 c.b0).toNat
  | 1 => (outputLane4 c.a1 c.b1).toNat
  | _ => (outputLane4 c.a2 c.b2).toNat

/-- Incoming 12-bit seam state of one column triple. -/
def d5lColIn_proved (c : D5LColMasks_proved) : Nat :=
  certBoundary12Pack (d5lColInNib_proved c 0) (d5lColInNib_proved c 1)
    (d5lColInNib_proved c 2)

/-- Outgoing 12-bit seam state of one column triple. -/
def d5lColOut_proved (c : D5LColMasks_proved) : Nat :=
  certBoundary12Pack (d5lColOutNib_proved c 0) (d5lColOutNib_proved c 1)
    (d5lColOutNib_proved c 2)

/-- Seam potential of a 12-bit boundary state. -/
def d5lPotAt_proved (s : Nat) : Int :=
  certTransferPotential.getD s 0

/-- Exact internal uncovered count of a row triple (35 D-edges). -/
def d5lExactInternal_proved (e0 e1 e2 : UInt64) : Nat :=
  35 - popcount64 (e0 ||| e1 ||| e2)

/-- Exact rung uncovered count from the three w exposure bits. -/
def d5lExactRung_proved (w0 w1 w2 : Bool) : Nat :=
  if w0 || w1 || w2 then 0 else 1

/-- The lower rung part coincides with the exact rung count by
construction: the rung is covered exactly when some matching exposes
w on both sides. -/
theorem d5lRungCoincide_proved (c : D5LColMasks_proved) :
    (if d5lWBit_proved c.a0 || d5lWBit_proved c.a1 || d5lWBit_proved c.a2
      then 0 else 1) =
    d5lExactRung_proved (d5lWBit_proved c.a0) (d5lWBit_proved c.a1)
      (d5lWBit_proved c.a2) := by
  rfl

/-- The lower lane part is the exact outgoing-lane uncovered count:
`connectorCost` counts lanes taken by no matching, and a lane edge is
covered exactly when its tail terminal is exposed. -/
theorem d5lLaneCoincide_proved (c : D5LColMasks_proved) :
    connectorCost ((outputLane4 c.a0 c.b0).toNat +
      16 * (outputLane4 c.a1 c.b1).toNat +
      256 * (outputLane4 c.a2 c.b2).toNat).toUInt32 =
    connectorCost ((d5lColOutNib_proved c 0) +
      16 * (d5lColOutNib_proved c 1) +
      256 * (d5lColOutNib_proved c 2)).toUInt32 := by
  rfl

/-! ## Internal reflection: exact internal charge dominates the table -/

/-- Closed check: for every row-index triple, the exact internal
uncovered count dominates the profile cost entry. -/
def d5lInternalCheck_proved : Bool :=
  (List.finRange 146).all fun i0 : Fin 146 =>
    (List.finRange 146).all fun i1 : Fin 146 =>
      (List.finRange 146).all fun i2 : Fin 146 =>
        decide (d5lExactInternal_proved
          (certMatchingEdgeBits.getD i0.val 0)
          (certMatchingEdgeBits.getD i1.val 0)
          (certMatchingEdgeBits.getD i2.val 0) ≥
          (certProfileCostData.getD (profileStateIndex
            (certMatchingMasks.getD i0.val 0)
            (certMatchingMasks.getD i1.val 0)
            (certMatchingMasks.getD i2.val 0)) 0).toNat)

/-- Pointwise: the packed internal reflection gives the exact-count bound
for one row triple (rows are the table rows; masks and edge words are the
packed values). -/
theorem d5lInternal_of_ok (i0 i1 i2 : Nat) (h0 : i0 < 146) (h1 : i1 < 146)
    (h2 : i2 < 146) (hok : internalOK i0 i1 i2 = true) :
    (certProfileCostData.getD (profileStateIndex (certMatchingMasks.getD i0 0)
      (certMatchingMasks.getD i1 0) (certMatchingMasks.getD i2 0)) 0).toNat ≤
    d5lExactInternal_proved (certMatchingEdgeBits.getD i0 0)
      (certMatchingEdgeBits.getD i1 0) (certMatchingEdgeBits.getD i2 0) := by
  rw [edge_link i0 h0, edge_link i1 h1, edge_link i2 h2,
    mask_link i0 h0, mask_link i1 h1, mask_link i2 h2]
  have hw : (UInt64.ofNat (rowEn i0) ||| UInt64.ofNat (rowEn i1) |||
      UInt64.ofNat (rowEn i2)).toNat = rowEn i0 ||| rowEn i1 ||| rowEn i2 := by
    rw [UInt64.toNat_or, UInt64.toNat_or, ofNat_toNat64 _ (rowEn_lt64 i0),
      ofNat_toNat64 _ (rowEn_lt64 i1), ofNat_toNat64 _ (rowEn_lt64 i2)]
  have hlt : rowEn i0 ||| rowEn i1 ||| rowEn i2 < 2 ^ 40 := by
    have a := lt_of_lt_of_le (rowEn_lt35 i0 h0) (Nat.pow_le_pow_right (by norm_num) (by norm_num : 35 ≤ 40))
    have b := lt_of_lt_of_le (rowEn_lt35 i1 h1) (Nat.pow_le_pow_right (by norm_num) (by norm_num : 35 ≤ 40))
    have c := lt_of_lt_of_le (rowEn_lt35 i2 h2) (Nat.pow_le_pow_right (by norm_num) (by norm_num : 35 ≤ 40))
    exact Nat.or_lt_two_pow (Nat.or_lt_two_pow a b) c
  have hcount : d5lExactInternal_proved (UInt64.ofNat (rowEn i0))
      (UInt64.ofNat (rowEn i1)) (UInt64.ofNat (rowEn i2)) =
      35 - popP (rowEn i0 ||| rowEn i1 ||| rowEn i2) := by
    unfold d5lExactInternal_proved
    rw [popcount64_eq_popP _ (by rw [hw]; exact hlt), hw]
  have hprof : profileStateIndex (UInt32.ofNat (rowMn i0)) (UInt32.ofNat (rowMn i1))
      (UInt32.ofNat (rowMn i2)) = stIdxP (rowMn i0) (rowMn i1) (rowMn i2) :=
    profileStateIndex_ofNat _ _ _ (rowMn_lt32 i0 h0) (rowMn_lt32 i1 h1) (rowMn_lt32 i2 h2)
  rw [hprof, hcount, costP_link _ (stIdxP_lt _ _ _)]
  exact of_decide_eq_true hok

/-- Closed internal check, from the packed chunks. -/
theorem d5lInternalCheck_eq_proved :
    d5lInternalCheck_proved = true := by
  unfold d5lInternalCheck_proved
  rw [List.all_eq_true]
  intro i0 _
  rw [List.all_eq_true]
  intro i1 _
  rw [List.all_eq_true]
  intro i2 _
  exact decide_eq_true (d5lInternal_of_ok i0.val i1.val i2.val i0.isLt i1.isLt i2.isLt
    (internalOK_all _ _ _ i0.isLt i1.isLt i2.isLt))

/-- Semantic internal reflection over row triples. -/
theorem d5lInternalExact_ge_lower_proved (i0 i1 i2 : Fin 146) :
    (certProfileCostData.getD (profileStateIndex
      (certMatchingMasks.getD i0.val 0)
      (certMatchingMasks.getD i1.val 0)
      (certMatchingMasks.getD i2.val 0)) 0).toNat ≤
    d5lExactInternal_proved
      (certMatchingEdgeBits.getD i0.val 0)
      (certMatchingEdgeBits.getD i1.val 0)
      (certMatchingEdgeBits.getD i2.val 0) := by
  have h := d5lInternalCheck_eq_proved
  rw [d5lInternalCheck_proved, List.all_eq_true] at h
  have h0 := h i0 (List.mem_finRange i0)
  rw [List.all_eq_true] at h0
  have h1 := h0 i1 (List.mem_finRange i1)
  rw [List.all_eq_true] at h1
  have h2 := h1 i2 (List.mem_finRange i2)
  exact of_decide_eq_true h2

/-! ## Per-column transition certificate -/

/-- Closed per-column check: for every rung class and every choice of
A/B masks from the corresponding pools, twice the lower charge plus the
seam potential drop is at least eleven. -/
def d5lColTransCheck_proved : Bool :=
  ([false, true]).all fun w0 : Bool =>
    ([false, true]).all fun w1 : Bool =>
      ([false, true]).all fun w2 : Bool =>
        ((d5lWPool_proved w0).all fun a0 : UInt32 =>
          ((d5lWPool_proved w1).all fun a1 : UInt32 =>
            ((d5lWPool_proved w2).all fun a2 : UInt32 =>
              ((d5lWPool_proved w0).all fun b0 : UInt32 =>
                ((d5lWPool_proved w1).all fun b1 : UInt32 =>
                  ((d5lWPool_proved w2).all fun b2 : UInt32 =>
                    if (11 : Int) ≤ 2 * (d5lColCharge_proved
                        { a0 := a0, a1 := a1, a2 := a2,
                          b0 := b0, b1 := b1, b2 := b2 } : Int) +
                        (d5lPotAt_proved (d5lColIn_proved
                          { a0 := a0, a1 := a1, a2 := a2,
                            b0 := b0, b1 := b1, b2 := b2 }) -
                          d5lPotAt_proved (d5lColOut_proved
                          { a0 := a0, a1 := a1, a2 := a2,
                            b0 := b0, b1 := b1, b2 := b2 }))
                    then true else false))))))

/-- The w-bit of a small mask is its bit 2 (finite check over all 32 masks). -/
theorem d5lWBit_link_all :
    rangeAll (fun v => decide (d5lWBit_proved (UInt32.ofNat v) = decide (v / 4 % 2 = 1)))
      0 32 = true := by
  decide +kernel

theorem d5lWBit_ofNat (x : Nat) (hx : x < 32) :
    d5lWBit_proved (UInt32.ofNat x) = decide (x / 4 % 2 = 1) :=
  of_decide_eq_true (rangeAll_spec _ 0 32 d5lWBit_link_all x (Nat.zero_le _) hx)

/-- Pool membership is an index into the packed pool table. -/
theorem d5lPool_index (w : Bool) (a : UInt32) (h : a ∈ d5lWPool_proved w) :
    ∃ i, i < 8 ∧ a = UInt32.ofNat (poolP (if w then 1 else 0) i) := by
  cases w
  · simp only [d5lWPool_proved, List.mem_cons, List.mem_nil_iff, or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨0, by decide, by decide⟩
    · exact ⟨1, by decide, by decide⟩
    · exact ⟨2, by decide, by decide⟩
    · exact ⟨3, by decide, by decide⟩
    · exact ⟨4, by decide, by decide⟩
    · exact ⟨5, by decide, by decide⟩
    · exact ⟨6, by decide, by decide⟩
    · exact ⟨7, by decide, by decide⟩
  · simp only [d5lWPool_proved, List.mem_cons, List.mem_nil_iff, or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨0, by decide, by decide⟩
    · exact ⟨1, by decide, by decide⟩
    · exact ⟨2, by decide, by decide⟩
    · exact ⟨3, by decide, by decide⟩
    · exact ⟨4, by decide, by decide⟩
    · exact ⟨5, by decide, by decide⟩
    · exact ⟨6, by decide, by decide⟩
    · exact ⟨7, by decide, by decide⟩

/-- Semantic per-column bound from the packed column reflection. -/
theorem d5lColLeaf_of_ok (w0 w1 w2 i0 i1 i2 j0 j1 j2 : Nat)
    (hok : colOK (poolP w0 i0) (poolP w1 i1) (poolP w2 i2)
      (poolP w0 j0) (poolP w1 j1) (poolP w2 j2) = true) :
    (11 : Int) ≤ 2 * (d5lColCharge_proved
        { a0 := UInt32.ofNat (poolP w0 i0), a1 := UInt32.ofNat (poolP w1 i1),
          a2 := UInt32.ofNat (poolP w2 i2), b0 := UInt32.ofNat (poolP w0 j0),
          b1 := UInt32.ofNat (poolP w1 j1), b2 := UInt32.ofNat (poolP w2 j2) } : Int) +
      (d5lPotAt_proved (d5lColIn_proved
          { a0 := UInt32.ofNat (poolP w0 i0), a1 := UInt32.ofNat (poolP w1 i1),
            a2 := UInt32.ofNat (poolP w2 i2), b0 := UInt32.ofNat (poolP w0 j0),
            b1 := UInt32.ofNat (poolP w1 j1), b2 := UInt32.ofNat (poolP w2 j2) }) -
        d5lPotAt_proved (d5lColOut_proved
          { a0 := UInt32.ofNat (poolP w0 i0), a1 := UInt32.ofNat (poolP w1 i1),
            a2 := UInt32.ofNat (poolP w2 i2), b0 := UInt32.ofNat (poolP w0 j0),
            b1 := UInt32.ofNat (poolP w1 j1), b2 := UInt32.ofNat (poolP w2 j2) })) := by
  have p0 := poolP_lt w0 i0
  have p1 := poolP_lt w1 i1
  have p2 := poolP_lt w2 i2
  have q0 := poolP_lt w0 j0
  have q1 := poolP_lt w1 j1
  have q2 := poolP_lt w2 j2
  have la0 := lanes_link (poolP w0 i0) (poolP w0 j0) p0 q0
  have la1 := lanes_link (poolP w1 i1) (poolP w1 j1) p1 q1
  have la2 := lanes_link (poolP w2 i2) (poolP w2 j2) p2 q2
  have hin0 := inP_lt (poolP w0 i0) (poolP w0 j0)
  have hin1 := inP_lt (poolP w1 i1) (poolP w1 j1)
  have hin2 := inP_lt (poolP w2 i2) (poolP w2 j2)
  have hout0 := outP_lt (poolP w0 i0) (poolP w0 j0)
  have hout1 := outP_lt (poolP w1 i1) (poolP w1 j1)
  have hout2 := outP_lt (poolP w2 i2) (poolP w2 j2)
  have hinS : inP (poolP w0 i0) (poolP w0 j0) + 16 * inP (poolP w1 i1) (poolP w1 j1) +
      256 * inP (poolP w2 i2) (poolP w2 j2) < 4096 := by omega
  have houtS : outP (poolP w0 i0) (poolP w0 j0) + 16 * outP (poolP w1 i1) (poolP w1 j1) +
      256 * outP (poolP w2 i2) (poolP w2 j2) < 4096 := by omega
  unfold colOK at hok
  simp only [decide_eq_true_eq] at hok
  unfold d5lColCharge_proved d5lColIn_proved d5lColOut_proved d5lColInNib_proved
    d5lColOutNib_proved d5lPotAt_proved
  simp only [profileStateIndex_ofNat _ _ _ p0 p1 p2, profileStateIndex_ofNat _ _ _ q0 q1 q2,
    d5lWBit_ofNat _ (poolP_lt _ _)]
  rw [la0.1, la1.1, la2.1, la0.2, la1.2, la2.2]
  rw [costP_link _ (stIdxP_lt _ _ _), costP_link _ (stIdxP_lt _ _ _)]
  have hc : connectorCost (Nat.toUInt32 (outP (poolP w0 i0) (poolP w0 j0) +
      16 * outP (poolP w1 i1) (poolP w1 j1) + 256 * outP (poolP w2 i2) (poolP w2 j2))) =
      connP (outP (poolP w0 i0) (poolP w0 j0) + 16 * outP (poolP w1 i1) (poolP w1 j1) +
        256 * outP (poolP w2 i2) (poolP w2 j2)) := conn_link _ houtS
  rw [hc]
  unfold certBoundary12Pack
  rw [negPotP_link _ hinS, negPotP_link _ houtS]
  simp only [Bool.or_eq_true, decide_eq_true_eq]
  split_ifs at hok ⊢ <;> push_cast at hok ⊢ <;> omega

theorem d5lColTransCheck_eq_proved :
    d5lColTransCheck_proved = true := by
  unfold d5lColTransCheck_proved
  rw [List.all_eq_true]
  intro w0 _
  rw [List.all_eq_true]
  intro w1 _
  rw [List.all_eq_true]
  intro w2 _
  rw [List.all_eq_true]
  intro a0 ha0
  rw [List.all_eq_true]
  intro a1 ha1
  rw [List.all_eq_true]
  intro a2 ha2
  rw [List.all_eq_true]
  intro b0 hb0
  rw [List.all_eq_true]
  intro b1 hb1
  rw [List.all_eq_true]
  intro b2 hb2
  obtain ⟨i0, hi0, rfl⟩ := d5lPool_index w0 a0 ha0
  obtain ⟨i1, hi1, rfl⟩ := d5lPool_index w1 a1 ha1
  obtain ⟨i2, hi2, rfl⟩ := d5lPool_index w2 a2 ha2
  obtain ⟨j0, hj0, rfl⟩ := d5lPool_index w0 b0 hb0
  obtain ⟨j1, hj1, rfl⟩ := d5lPool_index w1 b1 hb1
  obtain ⟨j2, hj2, rfl⟩ := d5lPool_index w2 b2 hb2
  have hok := colOK_all (if w0 then 1 else 0) (if w1 then 1 else 0) (if w2 then 1 else 0)
    (by cases w0 <;> decide) (by cases w1 <;> decide) (by cases w2 <;> decide)
    i0 i1 i2 j0 j1 j2 hi0 hi1 hi2 hj0 hj1 hj2
  rw [ite_eq_left (d5lColLeaf_of_ok _ _ _ i0 i1 i2 j0 j1 j2 hok)]

/-- Semantic per-column transition bound over admissible column
triples. -/
theorem d5lColTrans_proved (c : D5LColMasks_proved)
    (h : d5lColAdm_proved c = true) :
    (11 : Int) ≤ 2 * (d5lColCharge_proved c : Int) +
      (d5lPotAt_proved (d5lColIn_proved c) -
        d5lPotAt_proved (d5lColOut_proved c)) := by
  have hcheck := d5lColTransCheck_eq_proved
  rw [d5lColTransCheck_proved, List.all_eq_true] at hcheck
  have hadm := h
  rw [d5lColAdm_proved, decide_eq_true_eq] at hadm
  obtain ⟨ha0, ha1, ha2, hb0, hb1, hb2, hw0, hw1, hw2⟩ := hadm
  have pa0 := d5lPoolMem_proved c.a0 ha0
  have pa1 := d5lPoolMem_proved c.a1 ha1
  have pa2 := d5lPoolMem_proved c.a2 ha2
  have pb0 := d5lPoolMem_proved c.b0 hb0
  have pb1 := d5lPoolMem_proved c.b1 hb1
  have pb2 := d5lPoolMem_proved c.b2 hb2
  rw [←hw0] at pb0
  rw [←hw1] at pb1
  rw [←hw2] at pb2
  have h0 := hcheck (d5lWBit_proved c.a0) (d5lBoolMem_proved _)
  rw [List.all_eq_true] at h0
  have h1 := h0 (d5lWBit_proved c.a1) (d5lBoolMem_proved _)
  rw [List.all_eq_true] at h1
  have h2 := h1 (d5lWBit_proved c.a2) (d5lBoolMem_proved _)
  rw [List.all_eq_true] at h2
  have g0 := h2 _ pa0
  rw [List.all_eq_true] at g0
  have g1 := g0 _ pa1
  rw [List.all_eq_true] at g1
  have g2 := g1 _ pa2
  rw [List.all_eq_true] at g2
  have k0 := g2 _ pb0
  rw [List.all_eq_true] at k0
  have k1 := k0 _ pb1
  rw [List.all_eq_true] at k1
  have k2 := k1 _ pb2
  have hif : (if (11 : Int) ≤ 2 * (d5lColCharge_proved c : Int) +
      (d5lPotAt_proved (d5lColIn_proved c) -
        d5lPotAt_proved (d5lColOut_proved c)) then true else false) = true :=
    k2
  by_cases hP : (11 : Int) ≤ 2 * (d5lColCharge_proved c : Int) +
      (d5lPotAt_proved (d5lColIn_proved c) -
        d5lPotAt_proved (d5lColOut_proved c))
  · exact hP
  · rw [ite_eq_right hP] at hif
    exact absurd hif Bool.false_ne_true

/-! ## Four-column active block: 22 units after seam sharing -/

/-- One active four-column block: four consecutive column triples. -/
structure D5LBlock_proved where
  T0 : D5LColMasks_proved
  T1 : D5LColMasks_proved
  T2 : D5LColMasks_proved
  T3 : D5LColMasks_proved
  deriving DecidableEq, Repr

/-- Block compatibility: every column admissible and lane interfaces
agree across the three internal seams (outgoing of the left column
equals incoming of the right column, per matching and lane). -/
def d5lBlockCompat_proved (B : D5LBlock_proved) : Bool :=
  decide (d5lColAdm_proved B.T0 = true ∧ d5lColAdm_proved B.T1 = true ∧
    d5lColAdm_proved B.T2 = true ∧ d5lColAdm_proved B.T3 = true ∧
    d5lColOut_proved B.T0 = d5lColIn_proved B.T1 ∧
    d5lColOut_proved B.T1 = d5lColIn_proved B.T2 ∧
    d5lColOut_proved B.T2 = d5lColIn_proved B.T3)

/-- Lower charge of one active block: the sum of the four column lower
charges. -/
def d5lBlockLower_proved (B : D5LBlock_proved) : Nat :=
  d5lColCharge_proved B.T0 + d5lColCharge_proved B.T1 +
  d5lColCharge_proved B.T2 + d5lColCharge_proved B.T3

/-- Block units after seam sharing: the four lower charges plus half
the potential drop between the outer shared seams. The outer seam
states are shared with the neighbouring blocks, so these terms
telescope globally. -/
def d5lBlockUnits_proved (B : D5LBlock_proved) : Int :=
  (2 * (d5lBlockLower_proved B : Int) +
    (d5lPotAt_proved (d5lColIn_proved B.T0) -
      d5lPotAt_proved (d5lColOut_proved B.T3))) / 2

/-- Pure-variable telescoping arithmetic: four per-column bounds with
chained seam potentials sum to 44 doubled units. Stated over bare
variables so that no arithmetic tactic ever unfolds the charge or
potential definitions. -/
theorem d5lBlockArith_proved (c0 c1 c2 c3 : Int)
    (p0 q0 p1 q1 p2 q2 p3 q3 L : Int)
    (e0 : 11 ≤ 2 * c0 + (p0 - q0))
    (e1 : 11 ≤ 2 * c1 + (p1 - q1))
    (e2 : 11 ≤ 2 * c2 + (p2 - q2))
    (e3 : 11 ≤ 2 * c3 + (p3 - q3))
    (r01 : q0 = p1) (r12 : q1 = p2) (r23 : q2 = p3)
    (hsum : L = c0 + c1 + c2 + c3) :
    44 ≤ 2 * L + (p0 - q3) := by
  omega

/-- Pure-variable unit conversion: 44 doubled units give 22 units. -/
theorem d5lUnitsArith_proved (X : Int) (h : 44 ≤ X) : 22 ≤ X / 2 := by
  omega

/-- Doubled block inequality: 44 doubled units per compatible active
four-column block. -/
theorem d5lBlock44_proved (B : D5LBlock_proved)
    (h : d5lBlockCompat_proved B = true) :
    (44 : Int) ≤ 2 * (d5lBlockLower_proved B : Int) +
      (d5lPotAt_proved (d5lColIn_proved B.T0) -
        d5lPotAt_proved (d5lColOut_proved B.T3)) := by
  have hc := h
  rw [d5lBlockCompat_proved, decide_eq_true_eq] at hc
  obtain ⟨ha0, ha1, ha2, ha3, hs01, hs12, hs23⟩ := hc
  have e0 := d5lColTrans_proved B.T0 ha0
  have e1 := d5lColTrans_proved B.T1 ha1
  have e2 := d5lColTrans_proved B.T2 ha2
  have e3 := d5lColTrans_proved B.T3 ha3
  have r01 : d5lPotAt_proved (d5lColOut_proved B.T0) =
      d5lPotAt_proved (d5lColIn_proved B.T1) :=
    congrArg d5lPotAt_proved hs01
  have r12 : d5lPotAt_proved (d5lColOut_proved B.T1) =
      d5lPotAt_proved (d5lColIn_proved B.T2) :=
    congrArg d5lPotAt_proved hs12
  have r23 : d5lPotAt_proved (d5lColOut_proved B.T2) =
      d5lPotAt_proved (d5lColIn_proved B.T3) :=
    congrArg d5lPotAt_proved hs23
  have hsum : (d5lBlockLower_proved B : Int) =
      (d5lColCharge_proved B.T0 : Int) + (d5lColCharge_proved B.T1 : Int) +
      (d5lColCharge_proved B.T2 : Int) + (d5lColCharge_proved B.T3 : Int) := by
    rw [d5lBlockLower_proved]
    push_cast
    ring
  exact d5lBlockArith_proved _ _ _ _ _ _ _ _ _ _ _ _ _ e0 e1 e2 e3 r01 r12 r23
    hsum

/-- Main block inequality: every compatible active four-column block
carries at least 22 units after seam sharing. -/
theorem d5lBlockUnits_ge22_proved (B : D5LBlock_proved)
    (h : d5lBlockCompat_proved B = true) :
    22 ≤ d5lBlockUnits_proved B := by
  have h44 := d5lBlock44_proved B h
  have hunfold : d5lBlockUnits_proved B =
      (2 * (d5lBlockLower_proved B : Int) +
        (d5lPotAt_proved (d5lColIn_proved B.T0) -
          d5lPotAt_proved (d5lColOut_proved B.T3))) / 2 := rfl
  rw [hunfold]
  exact d5lUnitsArith_proved _ h44













end SnarkBounds
