module

public import SnarkBounds.CC5DilutionActiveBlocks
public import SnarkBounds.CC5DilutionPoleSideA
public import SnarkBounds.CC5DilutionPoleSideB
public import Cubic.Matching.External.Edmonds

@[expose] public section


namespace SnarkBounds

namespace D5LGlobalSummation

open Finset SimpleGraph

/-! # D5L-08: global summation (CC5 dilution)

Dependency: D5L-07 (active four-column extraction with `d5lColAdm = true`
and per-block `22 <= d5lBlockUnits_proved`).

This file proves that the active four-column blocks disjointly cover the
charged active columns, sums the per-block `22`-unit bound over the
`t * x` blocks, and derives the canonical uncovered lower bound
`dilutionDefect cc5DilutionData x t <= uncovered3Card ...` (plus its
canonical-count form via `cc5_dilutionDefect_eq`).

## Hypotheses on the charges and seam units

The theorem takes as a hypothesis the comparison of the finite charges
with the global count for the internal edges and outgoing lanes.
`d5lColCharge_le_exact_proved` bounds
the finite column charge by exact row-union counts, and
`d5lRungUncov_le_card_proved` bounds only the exact rung part by actual
charged uncovered edges. The remaining bit-word-to-card transfer for the
internal parts (dilution-side analogue of the lift `c5fBitsIdx` /
`pvSelSet` / `c5gThree_row_union_card` transfer) and the outgoing-lane
part is carried here as the explicit hypothesis `hcharge` of the main
theorem `cc5DilutionGraph_uncovered_lower_proved`.

A second carried hypothesis is `hunits`: the sum of the per-block seam
units is bounded by the sum of the per-block lower charges. Each block
individually satisfies `22 <= units` (canonical
`d5lBlockUnits_ge22_proved`, applied here per block); relating the
summed units (which contain outer-seam potential drops) to summed lower
charges needs the cross-block seam agreement (available from D5L-06/07
for every adjacent active column pair) plus a boundary-potential
estimate, which is not closed here.
-/

/-! ## Copies from D5L-07 (verbatim) -/

/-- Exposure mask assembled from five terminal bits (same shape as
`d5lAMask_proved` / `d5lBMask_proved`). -/
def d5lMaskOf_proved (b0 b1 b2 b3 b4 : Bool) : UInt32 :=
  (if b0 then 1 else 0) ||| (if b1 then 2 else 0) ||| (if b2 then 4 else 0) |||
  (if b3 then 8 else 0) ||| (if b4 then 16 else 0)

/-- Closed tabulation: nibble values as sums of their four bits. -/
theorem d5lNibbleVals_tabulate_proved (au av aw ax ay bu bv bw bx byy : Bool) :
    (outputLane4 (d5lMaskOf_proved au av aw ax ay)
      (d5lMaskOf_proved bu bv bw bx byy)).toNat =
      (if au then 1 else 0) + (if av then 2 else 0) +
        (if byy then 4 else 0) + (if bu then 8 else 0) ∧
    (inputLane4 (d5lMaskOf_proved au av aw ax ay)
      (d5lMaskOf_proved bu bv bw bx byy)).toNat =
      (if bv then 1 else 0) + (if bx then 2 else 0) +
        (if ax then 4 else 0) + (if ay then 8 else 0) := by
  cases au <;> cases av <;> cases aw <;> cases ax <;> cases ay <;>
    cases bu <;> cases bv <;> cases bw <;> cases bx <;> cases byy <;> decide

/-- The output nibble at `c` equals the input nibble at `nxt = Next c`:
both read the same four global lane edges at `c`. -/
theorem d5lOutInNibble_agree_proved (x y t : Nat)
    [NeZero (cc5DilutionColumnCount x y t)]
    (M : Cubic.Matching.PerfectMatchingEdges (cc5DilutionGraph x y t))
    (c nxt : Fin (cc5DilutionColumnCount x y t))
    (hnext : cc5DilutionNext x y t c = nxt) :
    (outputLane4 (d5lAMask_proved x y t M c)
      (d5lBMask_proved x y t M c)).toNat =
      (inputLane4 (d5lAMask_proved x y t M nxt)
        (d5lBMask_proved x y t M nxt)).toNat := by
  have hprev : cc5DilutionPrev x y t nxt = c := by
    rw [← hnext]
    exact cc5DilutionPrev_next x y t c
  have eA : d5lAMask_proved x y t M c = d5lMaskOf_proved
      (decide (d5lExtEdge_proved x y t c .A .u ∈ M.val))
      (decide (d5lExtEdge_proved x y t c .A .v ∈ M.val))
      (decide (d5lExtEdge_proved x y t c .A .w ∈ M.val))
      (decide (d5lExtEdge_proved x y t c .A .x ∈ M.val))
      (decide (d5lExtEdge_proved x y t c .A .y ∈ M.val)) := rfl
  have eB : d5lBMask_proved x y t M c = d5lMaskOf_proved
      (decide (d5lExtEdge_proved x y t c .B .u ∈ M.val))
      (decide (d5lExtEdge_proved x y t c .B .v ∈ M.val))
      (decide (d5lExtEdge_proved x y t c .B .w ∈ M.val))
      (decide (d5lExtEdge_proved x y t c .B .x ∈ M.val))
      (decide (d5lExtEdge_proved x y t c .B .y ∈ M.val)) := rfl
  have eA' : d5lAMask_proved x y t M nxt = d5lMaskOf_proved
      (decide (d5lExtEdge_proved x y t nxt .A .u ∈ M.val))
      (decide (d5lExtEdge_proved x y t nxt .A .v ∈ M.val))
      (decide (d5lExtEdge_proved x y t nxt .A .w ∈ M.val))
      (decide (d5lExtEdge_proved x y t nxt .A .x ∈ M.val))
      (decide (d5lExtEdge_proved x y t nxt .A .y ∈ M.val)) := rfl
  have eB' : d5lBMask_proved x y t M nxt = d5lMaskOf_proved
      (decide (d5lExtEdge_proved x y t nxt .B .u ∈ M.val))
      (decide (d5lExtEdge_proved x y t nxt .B .v ∈ M.val))
      (decide (d5lExtEdge_proved x y t nxt .B .w ∈ M.val))
      (decide (d5lExtEdge_proved x y t nxt .B .x ∈ M.val))
      (decide (d5lExtEdge_proved x y t nxt .B .y ∈ M.val)) := rfl
  rw [eA, eB, eA', eB',
    d5lExtEdge_out0_proved x y t c, d5lExtEdge_out1_proved x y t c,
    d5lExtEdge_out2_proved x y t c, d5lExtEdge_out3_proved x y t c,
    d5lExtEdge_in0_proved x y t c, d5lExtEdge_in1_proved x y t c,
    d5lExtEdge_in2_proved x y t c, d5lExtEdge_in3_proved x y t c,
    d5lExtEdge_in0_proved x y t nxt, d5lExtEdge_in1_proved x y t nxt,
    d5lExtEdge_in2_proved x y t nxt, d5lExtEdge_in3_proved x y t nxt,
    hprev, (d5lNibbleVals_tabulate_proved _ _ _ _ _ _ _ _ _ _).1,
    (d5lNibbleVals_tabulate_proved _ _ _ _ _ _ _ _ _ _).2]

/-- Adjacent column states agree on the shared seam: the outgoing packed
boundary of `T` at `c` equals the incoming packed boundary of `T'` at
`nxt = Next c`. Projection hypotheses match D5L-05's
`d5lThreeCol_extract_proved` output shape. -/
theorem d5lAdjSeam_agree_proved (x y t : Nat)
    [NeZero (cc5DilutionColumnCount x y t)]
    (M0 M1 M2 : Cubic.Matching.PerfectMatchingEdges (cc5DilutionGraph x y t))
    (c nxt : Fin (cc5DilutionColumnCount x y t))
    (hnext : cc5DilutionNext x y t c = nxt)
    (T T' : D5LColMasks_proved)
    (hA0 : T.a0 = d5lAMask_proved x y t M0 c)
    (hA1 : T.a1 = d5lAMask_proved x y t M1 c)
    (hA2 : T.a2 = d5lAMask_proved x y t M2 c)
    (hB0 : T.b0 = d5lBMask_proved x y t M0 c)
    (hB1 : T.b1 = d5lBMask_proved x y t M1 c)
    (hB2 : T.b2 = d5lBMask_proved x y t M2 c)
    (hA0' : T'.a0 = d5lAMask_proved x y t M0 nxt)
    (hA1' : T'.a1 = d5lAMask_proved x y t M1 nxt)
    (hA2' : T'.a2 = d5lAMask_proved x y t M2 nxt)
    (hB0' : T'.b0 = d5lBMask_proved x y t M0 nxt)
    (hB1' : T'.b1 = d5lBMask_proved x y t M1 nxt)
    (hB2' : T'.b2 = d5lBMask_proved x y t M2 nxt) :
    d5lColOut_proved T = d5lColIn_proved T' := by
  have n0 := d5lOutInNibble_agree_proved x y t M0 c nxt hnext
  have n1 := d5lOutInNibble_agree_proved x y t M1 c nxt hnext
  have n2 := d5lOutInNibble_agree_proved x y t M2 c nxt hnext
  rw [← hA0, ← hB0, ← hA0', ← hB0'] at n0
  rw [← hA1, ← hB1, ← hA1', ← hB1'] at n1
  rw [← hA2, ← hB2, ← hA2', ← hB2'] at n2
  unfold d5lColOut_proved d5lColIn_proved
  simp only [d5lColOutNib_proved, d5lColInNib_proved]
  rw [n0, n1, n2]

/-- Four pairwise-seamed admissible columns form a compatible active
four-column block. -/
theorem d5lBlock4Compat_of_adj_proved (T0 T1 T2 T3 : D5LColMasks_proved)
    (h0 : d5lColAdm_proved T0 = true)
    (h1 : d5lColAdm_proved T1 = true)
    (h2 : d5lColAdm_proved T2 = true)
    (h3 : d5lColAdm_proved T3 = true)
    (s01 : d5lColOut_proved T0 = d5lColIn_proved T1)
    (s12 : d5lColOut_proved T1 = d5lColIn_proved T2)
    (s23 : d5lColOut_proved T2 = d5lColIn_proved T3) :
    d5lBlockCompat_proved ⟨T0, T1, T2, T3⟩ = true := by
  rw [d5lBlockCompat_proved, decide_eq_true_eq]
  exact ⟨h0, h1, h2, h3, s01, s12, s23⟩

/-- Finite charge domination: the lower column charge is bounded by the exact
internal row-union counts plus the exact rung and outgoing-lane counts. -/
theorem d5lColCharge_le_exact_proved (T : D5LColMasks_proved)
    (iA0 iA1 iA2 iB0 iB1 iB2 : Fin 146)
    (eA0 eA1 eA2 eB0 eB1 eB2 : UInt64)
    (hA0 : T.a0 = certMatchingMasks.getD iA0.val 0)
    (hA1 : T.a1 = certMatchingMasks.getD iA1.val 0)
    (hA2 : T.a2 = certMatchingMasks.getD iA2.val 0)
    (hB0 : T.b0 = certMatchingMasks.getD iB0.val 0)
    (hB1 : T.b1 = certMatchingMasks.getD iB1.val 0)
    (hB2 : T.b2 = certMatchingMasks.getD iB2.val 0)
    (gA0 : eA0 = certMatchingEdgeBits.getD iA0.val 0)
    (gA1 : eA1 = certMatchingEdgeBits.getD iA1.val 0)
    (gA2 : eA2 = certMatchingEdgeBits.getD iA2.val 0)
    (gB0 : eB0 = certMatchingEdgeBits.getD iB0.val 0)
    (gB1 : eB1 = certMatchingEdgeBits.getD iB1.val 0)
    (gB2 : eB2 = certMatchingEdgeBits.getD iB2.val 0) :
    d5lColCharge_proved T ≤
      d5lExactInternal_proved eA0 eA1 eA2 +
        (d5lExactInternal_proved eB0 eB1 eB2 +
        (d5lExactRung_proved (d5lWBit_proved T.a0) (d5lWBit_proved T.a1)
            (d5lWBit_proved T.a2) +
          connectorCost ((outputLane4 T.a0 T.b0).toNat +
            16 * (outputLane4 T.a1 T.b1).toNat +
            256 * (outputLane4 T.a2 T.b2).toNat).toUInt32)) := by
  have hA := d5lInternalExact_ge_lower_proved iA0 iA1 iA2
  have hB := d5lInternalExact_ge_lower_proved iB0 iB1 iB2
  rw [← hA0, ← hA1, ← hA2] at hA
  rw [← hB0, ← hB1, ← hB2] at hB
  rw [← gA0, ← gA1, ← gA2] at hA
  rw [← gB0, ← gB1, ← gB2] at hB
  have hr := d5lRungCoincide_proved T
  unfold d5lColCharge_proved
  omega

/-- Exact rung count is bounded by the actual charged uncovered edges at `c`. -/
theorem d5lRungUncov_le_card_proved (x y t : Nat)
    [NeZero (cc5DilutionColumnCount x y t)]
    (M0 M1 M2 : Cubic.Matching.PerfectMatchingEdges (cc5DilutionGraph x y t))
    (c : Fin (cc5DilutionColumnCount x y t))
    (w0 w1 w2 : Bool)
    (h0 : w0 = decide (cc5DilutionRungEdge x y t c ∈ M0.val))
    (h1 : w1 = decide (cc5DilutionRungEdge x y t c ∈ M1.val))
    (h2 : w2 = decide (cc5DilutionRungEdge x y t c ∈ M2.val)) :
    d5lExactRung_proved w0 w1 w2 ≤
      ((cc5D5LChargedCol_proved x y t c) \
        (M0.val ∪ M1.val ∪ M2.val)).card := by
  unfold d5lExactRung_proved
  by_cases h : (w0 || w1 || w2) = true
  · rw [ite_eq_left h]
    exact Nat.zero_le _
  · rw [ite_eq_right h]
    have e0 : w0 = false := by cases w0 <;> simp_all
    have e1 : w1 = false := by cases w1 <;> simp_all
    have e2 : w2 = false := by cases w2 <;> simp_all
    have n0 : cc5DilutionRungEdge x y t c ∉ M0.val :=
      of_decide_eq_false (by rw [← h0, e0])
    have n1 : cc5DilutionRungEdge x y t c ∉ M1.val :=
      of_decide_eq_false (by rw [← h1, e1])
    have n2 : cc5DilutionRungEdge x y t c ∉ M2.val :=
      of_decide_eq_false (by rw [← h2, e2])
    have hmem : cc5DilutionRungEdge x y t c ∈
        (cc5D5LChargedCol_proved x y t c) \ (M0.val ∪ M1.val ∪ M2.val) := by
      rw [Finset.mem_sdiff]
      refine ⟨cc5D5LRung_mem_charged_proved x y t c, ?_⟩
      simp only [Finset.mem_union, not_or]
      exact ⟨⟨n0, n1⟩, n2⟩
    have hpos : 0 < (((cc5D5LChargedCol_proved x y t c) \
        (M0.val ∪ M1.val ∪ M2.val)).card) :=
      Finset.card_pos.mpr ⟨_, hmem⟩
    omega

/-- Fin column of residue `r` in active block `b`. -/
def d5lBlockCol_proved (x y t b r : Nat)
    (hb : b < t * x) (hr : r < 4) :
    Fin (cc5DilutionColumnCount x y t) :=
  ⟨4 * b + r, cc5ActiveBlockIdx_lt_columnCount_proved x y t b r hb hr⟩

/-- Successive residues in one block are related by `cc5DilutionNext`. -/
theorem d5lBlockNext_proved (x y t b r : Nat)
    [NeZero (cc5DilutionColumnCount x y t)]
    (hb : b < t * x) (hr : r < 4) (hr1 : r + 1 < 4) :
    cc5DilutionNext x y t (d5lBlockCol_proved x y t b r hb hr) =
      d5lBlockCol_proved x y t b (r + 1) hb hr1 := by
  apply Fin.ext
  have hlt : 4 * b + (r + 1) < cc5DilutionColumnCount x y t :=
    cc5ActiveBlockIdx_lt_columnCount_proved x y t b (r + 1) hb hr1
  have heq : 4 * b + r + 1 = 4 * b + (r + 1) := by omega
  show (4 * b + r + 1) % cc5DilutionColumnCount x y t = 4 * b + (r + 1)
  rw [heq, Nat.mod_eq_of_lt hlt]

/-- Every block column carries the `.active` column word. -/
theorem d5lBlockCol_word_proved (x y t b r : Nat)
    (hb : b < t * x) (hr : r < 4) :
    cc5DilutionWord x y t (d5lBlockCol_proved x y t b r hb hr) = .active :=
  cc5ActiveBlockWord_active_proved x y t b r hb hr _ rfl

/-- Four column states projecting to the semantic masks at four
chained columns form a compatible block. The projection hypotheses
are exactly D5L-05's `d5lThreeCol_extract_proved` output shape, so
D5L-08 can feed extracted triples directly. -/
theorem d5lBlock4_of_cols_proved (x y t : Nat)
    [NeZero (cc5DilutionColumnCount x y t)]
    (M0 M1 M2 : Cubic.Matching.PerfectMatchingEdges (cc5DilutionGraph x y t))
    (c0 c1 c2 c3 : Fin (cc5DilutionColumnCount x y t))
    (n01 : cc5DilutionNext x y t c0 = c1)
    (n12 : cc5DilutionNext x y t c1 = c2)
    (n23 : cc5DilutionNext x y t c2 = c3)
    (T0 T1 T2 T3 : D5LColMasks_proved)
    (p00 : T0.a0 = d5lAMask_proved x y t M0 c0)
    (p01 : T0.a1 = d5lAMask_proved x y t M1 c0)
    (p02 : T0.a2 = d5lAMask_proved x y t M2 c0)
    (p03 : T0.b0 = d5lBMask_proved x y t M0 c0)
    (p04 : T0.b1 = d5lBMask_proved x y t M1 c0)
    (p05 : T0.b2 = d5lBMask_proved x y t M2 c0)
    (p10 : T1.a0 = d5lAMask_proved x y t M0 c1)
    (p11 : T1.a1 = d5lAMask_proved x y t M1 c1)
    (p12 : T1.a2 = d5lAMask_proved x y t M2 c1)
    (p13 : T1.b0 = d5lBMask_proved x y t M0 c1)
    (p14 : T1.b1 = d5lBMask_proved x y t M1 c1)
    (p15 : T1.b2 = d5lBMask_proved x y t M2 c1)
    (p20 : T2.a0 = d5lAMask_proved x y t M0 c2)
    (p21 : T2.a1 = d5lAMask_proved x y t M1 c2)
    (p22 : T2.a2 = d5lAMask_proved x y t M2 c2)
    (p23 : T2.b0 = d5lBMask_proved x y t M0 c2)
    (p24 : T2.b1 = d5lBMask_proved x y t M1 c2)
    (p25 : T2.b2 = d5lBMask_proved x y t M2 c2)
    (p30 : T3.a0 = d5lAMask_proved x y t M0 c3)
    (p31 : T3.a1 = d5lAMask_proved x y t M1 c3)
    (p32 : T3.a2 = d5lAMask_proved x y t M2 c3)
    (p33 : T3.b0 = d5lBMask_proved x y t M0 c3)
    (p34 : T3.b1 = d5lBMask_proved x y t M1 c3)
    (p35 : T3.b2 = d5lBMask_proved x y t M2 c3)
    (hadm0 : d5lColAdm_proved T0 = true)
    (hadm1 : d5lColAdm_proved T1 = true)
    (hadm2 : d5lColAdm_proved T2 = true)
    (hadm3 : d5lColAdm_proved T3 = true) :
    d5lBlockCompat_proved ⟨T0, T1, T2, T3⟩ = true := by
  have s01 := d5lAdjSeam_agree_proved x y t M0 M1 M2 c0 c1 n01 T0 T1
    p00 p01 p02 p03 p04 p05 p10 p11 p12 p13 p14 p15
  have s12 := d5lAdjSeam_agree_proved x y t M0 M1 M2 c1 c2 n12 T1 T2
    p10 p11 p12 p13 p14 p15 p20 p21 p22 p23 p24 p25
  have s23 := d5lAdjSeam_agree_proved x y t M0 M1 M2 c2 c3 n23 T2 T3
    p20 p21 p22 p23 p24 p25 p30 p31 p32 p33 p34 p35
  exact d5lBlock4Compat_of_adj_proved T0 T1 T2 T3
    hadm0 hadm1 hadm2 hadm3 s01 s12 s23

/-- Index-level corollary: for every canonical active-block index
`b < t * x`, the four block columns are chained by `Next` and the
same compatible block with summed charge is obtained. This is the
D5L-08-ready shape: D5L-08 supplies the four extracted column states
(from D5L-05's `d5lThreeCol_extract_proved` at each block column) and
the w-bit identities, then sums over `b`. -/
theorem d5lActiveBlock_of_index_proved (x y t : Nat)
    [NeZero (cc5DilutionColumnCount x y t)]
    (M0 M1 M2 : Cubic.Matching.PerfectMatchingEdges (cc5DilutionGraph x y t))
    (b : Nat) (hb : b < t * x)
    (T0 T1 T2 T3 : D5LColMasks_proved)
    (p00 : T0.a0 = d5lAMask_proved x y t M0 (d5lBlockCol_proved x y t b 0 hb (by omega)))
    (p01 : T0.a1 = d5lAMask_proved x y t M1 (d5lBlockCol_proved x y t b 0 hb (by omega)))
    (p02 : T0.a2 = d5lAMask_proved x y t M2 (d5lBlockCol_proved x y t b 0 hb (by omega)))
    (p03 : T0.b0 = d5lBMask_proved x y t M0 (d5lBlockCol_proved x y t b 0 hb (by omega)))
    (p04 : T0.b1 = d5lBMask_proved x y t M1 (d5lBlockCol_proved x y t b 0 hb (by omega)))
    (p05 : T0.b2 = d5lBMask_proved x y t M2 (d5lBlockCol_proved x y t b 0 hb (by omega)))
    (p10 : T1.a0 = d5lAMask_proved x y t M0 (d5lBlockCol_proved x y t b 1 hb (by omega)))
    (p11 : T1.a1 = d5lAMask_proved x y t M1 (d5lBlockCol_proved x y t b 1 hb (by omega)))
    (p12 : T1.a2 = d5lAMask_proved x y t M2 (d5lBlockCol_proved x y t b 1 hb (by omega)))
    (p13 : T1.b0 = d5lBMask_proved x y t M0 (d5lBlockCol_proved x y t b 1 hb (by omega)))
    (p14 : T1.b1 = d5lBMask_proved x y t M1 (d5lBlockCol_proved x y t b 1 hb (by omega)))
    (p15 : T1.b2 = d5lBMask_proved x y t M2 (d5lBlockCol_proved x y t b 1 hb (by omega)))
    (p20 : T2.a0 = d5lAMask_proved x y t M0 (d5lBlockCol_proved x y t b 2 hb (by omega)))
    (p21 : T2.a1 = d5lAMask_proved x y t M1 (d5lBlockCol_proved x y t b 2 hb (by omega)))
    (p22 : T2.a2 = d5lAMask_proved x y t M2 (d5lBlockCol_proved x y t b 2 hb (by omega)))
    (p23 : T2.b0 = d5lBMask_proved x y t M0 (d5lBlockCol_proved x y t b 2 hb (by omega)))
    (p24 : T2.b1 = d5lBMask_proved x y t M1 (d5lBlockCol_proved x y t b 2 hb (by omega)))
    (p25 : T2.b2 = d5lBMask_proved x y t M2 (d5lBlockCol_proved x y t b 2 hb (by omega)))
    (p30 : T3.a0 = d5lAMask_proved x y t M0 (d5lBlockCol_proved x y t b 3 hb (by omega)))
    (p31 : T3.a1 = d5lAMask_proved x y t M1 (d5lBlockCol_proved x y t b 3 hb (by omega)))
    (p32 : T3.a2 = d5lAMask_proved x y t M2 (d5lBlockCol_proved x y t b 3 hb (by omega)))
    (p33 : T3.b0 = d5lBMask_proved x y t M0 (d5lBlockCol_proved x y t b 3 hb (by omega)))
    (p34 : T3.b1 = d5lBMask_proved x y t M1 (d5lBlockCol_proved x y t b 3 hb (by omega)))
    (p35 : T3.b2 = d5lBMask_proved x y t M2 (d5lBlockCol_proved x y t b 3 hb (by omega)))
    (hadm0 : d5lColAdm_proved T0 = true)
    (hadm1 : d5lColAdm_proved T1 = true)
    (hadm2 : d5lColAdm_proved T2 = true)
    (hadm3 : d5lColAdm_proved T3 = true) :
    ∃ B : D5LBlock_proved, B = ⟨T0, T1, T2, T3⟩ ∧
      d5lBlockCompat_proved B = true ∧
      (22 : Int) ≤ d5lBlockUnits_proved B ∧
      d5lBlockLower_proved B =
        d5lColCharge_proved T0 + d5lColCharge_proved T1 +
          d5lColCharge_proved T2 + d5lColCharge_proved T3 := by
  have n01 : cc5DilutionNext x y t
      (d5lBlockCol_proved x y t b 0 hb (by omega)) =
      d5lBlockCol_proved x y t b 1 hb (by omega) := by
    have h := d5lBlockNext_proved x y t b 0 hb (by omega) (by omega)
    simpa using h
  have n12 : cc5DilutionNext x y t
      (d5lBlockCol_proved x y t b 1 hb (by omega)) =
      d5lBlockCol_proved x y t b 2 hb (by omega) := by
    have h := d5lBlockNext_proved x y t b 1 hb (by omega) (by omega)
    simpa using h
  have n23 : cc5DilutionNext x y t
      (d5lBlockCol_proved x y t b 2 hb (by omega)) =
      d5lBlockCol_proved x y t b 3 hb (by omega) := by
    have h := d5lBlockNext_proved x y t b 2 hb (by omega) (by omega)
    simpa using h
  have hcompat := d5lBlock4_of_cols_proved x y t M0 M1 M2 _ _ _ _
    n01 n12 n23 T0 T1 T2 T3
    p00 p01 p02 p03 p04 p05 p10 p11 p12 p13 p14 p15
    p20 p21 p22 p23 p24 p25 p30 p31 p32 p33 p34 p35
    hadm0 hadm1 hadm2 hadm3
  have hunits := d5lBlockUnits_ge22_proved ⟨T0, T1, T2, T3⟩ hcompat
  exact ⟨⟨T0, T1, T2, T3⟩, rfl, hcompat, hunits, rfl⟩

/-! ## Charged columns sit inside the graph edge set -/

/-- Every charged edge of `c` is a graph edge. Internal side images land
in the graph via the internal relation; rung and lanes are canonical
graph edges. -/
theorem cc5D5LChargedCol_subset_edge_proved (x y t : Nat)
    [NeZero (cc5DilutionColumnCount x y t)]
    (c : Fin (cc5DilutionColumnCount x y t)) :
    cc5D5LChargedCol_proved x y t c ⊆ (cc5DilutionGraph x y t).edgeFinset := by
  intro e he
  simp only [cc5D5LChargedCol_proved, cc5D5LInternalSide_proved,
    cc5D5LChargedLanes_proved, Finset.mem_union, Finset.mem_singleton,
    Finset.mem_image, Finset.mem_univ, true_and] at he
  rcases he with ((⟨e0, he0, rfl⟩ | ⟨e0, he0, rfl⟩) | hrung) | ⟨l, rfl⟩
  · obtain ⟨a, b, rfl⟩ := sym2_exists e0
    rw [Sym2.map_mk]
    have hadj : (cc5DilutionLocalGraph (cc5DilutionWord x y t c)).Adj a b := by
      rw [← SimpleGraph.mem_edgeSet, ← SimpleGraph.mem_edgeFinset]
      exact he0
    show s((⟨c, .A, a⟩ : CC5DilutionVertex x y t),
        (⟨c, .A, b⟩ : CC5DilutionVertex x y t)) ∈
        (cc5DilutionGraph x y t).edgeFinset
    rw [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet,
      cc5DilutionGraph_eq_fromRel x y t, SimpleGraph.fromRel_adj]
    refine ⟨?_, Or.inl (Or.inl ⟨c, .A, a, b, rfl, rfl, hadj⟩)⟩
    intro hcon
    have hab : a = b := by
      simpa only [PSigma.mk.injEq, heq_eq_eq, true_and,
        Prod.mk.injEq] using hcon
    exact SimpleGraph.ne_of_adj _ hadj hab
  · obtain ⟨a, b, rfl⟩ := sym2_exists e0
    rw [Sym2.map_mk]
    have hadj : (cc5DilutionLocalGraph (cc5DilutionWord x y t c)).Adj a b := by
      rw [← SimpleGraph.mem_edgeSet, ← SimpleGraph.mem_edgeFinset]
      exact he0
    show s((⟨c, .B, a⟩ : CC5DilutionVertex x y t),
        (⟨c, .B, b⟩ : CC5DilutionVertex x y t)) ∈
        (cc5DilutionGraph x y t).edgeFinset
    rw [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet,
      cc5DilutionGraph_eq_fromRel x y t, SimpleGraph.fromRel_adj]
    refine ⟨?_, Or.inl (Or.inl ⟨c, .B, a, b, rfl, rfl, hadj⟩)⟩
    intro hcon
    have hab : a = b := by
      simpa only [PSigma.mk.injEq, heq_eq_eq, true_and,
        Prod.mk.injEq] using hcon
    exact SimpleGraph.ne_of_adj _ hadj hab
  · subst hrung
    exact d5cRung_mem_edge_proved x y t c
  · exact d5cLane_mem_edge_proved x y t c l

/-- The charged columns partition the graph edge set. -/
theorem cc5D5LChargedCol_biUnion_proved (x y t : Nat) (hx : 0 < x) (ht : 0 < t)
    [NeZero (cc5DilutionColumnCount x y t)] :
    Finset.univ.biUnion (cc5D5LChargedCol_proved x y t) =
      (cc5DilutionGraph x y t).edgeFinset := by
  ext e
  simp only [Finset.mem_biUnion, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨c, hc⟩
    exact cc5D5LChargedCol_subset_edge_proved x y t c hc
  · intro he
    exact cc5D5LChargedCol_cover_proved x y t hx ht e he

/-- The charged columns are pairwise disjoint. -/
theorem cc5D5LChargedCol_pairwise_proved (x y t : Nat)
    [NeZero (cc5DilutionColumnCount x y t)] (hx : 0 < x) (ht : 0 < t) :
    Set.PairwiseDisjoint ((Finset.univ :
      Finset (Fin (cc5DilutionColumnCount x y t))) : Set _)
      (cc5D5LChargedCol_proved x y t) := by
  intro c1 _ c2 _ hne
  exact cc5D5LChargedCol_disjoint_proved x y t hx ht c1 c2 hne

/-- Global uncovered count as a sum of per-column charged uncovered cards. -/
theorem cc5Dilution_uncovered_eq_sum_charged_proved (x y t : Nat)
    (hx : 0 < x) (ht : 0 < t)
    [NeZero (cc5DilutionColumnCount x y t)]
    (M0 M1 M2 : Cubic.Matching.PerfectMatchingEdges (cc5DilutionGraph x y t)) :
    uncovered3Card (cc5DilutionGraph x y t) M0 M1 M2 =
      ∑ c, ((cc5D5LChargedCol_proved x y t c) \
        (M0.val ∪ M1.val ∪ M2.val)).card := by
  have hcover : (cc5DilutionGraph x y t).edgeFinset =
      Finset.univ.biUnion (cc5D5LChargedCol_proved x y t) :=
    (cc5D5LChargedCol_biUnion_proved x y t hx ht).symm
  have hdis := cc5D5LChargedCol_pairwise_proved x y t hx ht
  exact uncovered3Card_eq_sum_charged _ M0 M1 M2 _ hcover hdis

/-! ## Active blocks disjointly cover the charged active columns -/

/-- Block column values are the Nat indices `4 * b + r`. -/
theorem d5lBlockCol_val_proved (x y t b r : Nat)
    (hb : b < t * x) (hr : r < 4) :
    (d5lBlockCol_proved x y t b r hb hr).val = 4 * b + r := rfl

/-- Columns of distinct blocks are distinct. -/
theorem d5lBlockCols_ne_proved (x y t b1 b2 r1 r2 : Nat)
    (hb1 : b1 < t * x) (hb2 : b2 < t * x) (hr1 : r1 < 4) (hr2 : r2 < 4)
    (hne : b1 ≠ b2) :
    d5lBlockCol_proved x y t b1 r1 hb1 hr1 ≠
      d5lBlockCol_proved x y t b2 r2 hb2 hr2 := by
  intro hcon
  have hval : 4 * b1 + r1 = 4 * b2 + r2 := congrArg Fin.val hcon
  exact cc5ActiveBlocks_disjoint_proved b1 b2 r1 r2 hr1 hr2 hne hval

/-- The four Fin columns of active block `b`. -/
def d5lBlockColsSet_proved (x y t : Nat) (b : Nat) (hb : b < t * x) :
    Finset (Fin (cc5DilutionColumnCount x y t)) :=
  Finset.image
    (fun r : Fin 4 => d5lBlockCol_proved x y t b r.val hb r.isLt) Finset.univ

/-- Distinct blocks give disjoint column sets. -/
theorem d5lBlockColsSet_disjoint_proved (x y t : Nat) (b1 b2 : Nat)
    (hb1 : b1 < t * x) (hb2 : b2 < t * x) (hne : b1 ≠ b2) :
    Disjoint (d5lBlockColsSet_proved x y t b1 hb1)
      (d5lBlockColsSet_proved x y t b2 hb2) := by
  rw [Finset.disjoint_left]
  intro c hc1 hc2
  simp only [d5lBlockColsSet_proved, Finset.mem_image, Finset.mem_univ,
    true_and] at hc1 hc2
  obtain ⟨r1, rfl⟩ := hc1
  obtain ⟨r2, hcon⟩ := hc2
  exact d5lBlockCols_ne_proved x y t b1 b2 r1.val r2.val
    hb1 hb2 r1.isLt r2.isLt hne hcon.symm

/-- Every active column lies in some block column set. -/
theorem d5lBlockColsSet_cover_active_proved (x y t : Nat)
    (c : Fin (cc5DilutionColumnCount x y t))
    (hc : cc5DilutionWord x y t c = .active) :
    ∃ b hb, c ∈ d5lBlockColsSet_proved x y t b hb := by
  have hlt : c.val < 4 * t * x :=
    (cc5DilutionWord_active_iff_proved x y t c).mp hc
  obtain ⟨b, r, hb, hr, heq⟩ :=
    cc5ActivePrefix_decomp_exists_proved x t c.val hlt
  refine ⟨b, hb, ?_⟩
  simp only [d5lBlockColsSet_proved, Finset.mem_image, Finset.mem_univ,
    true_and]
  refine ⟨⟨r, hr⟩, ?_⟩
  have hval : (d5lBlockCol_proved x y t b (⟨r, hr⟩ : Fin 4).val hb
      (⟨r, hr⟩ : Fin 4).isLt).val = c.val := by
    show 4 * b + r = c.val
    omega
  exact Fin.ext hval

/-- The card sum over one block column set is the four-residue sum. -/
theorem d5lBlockColsSet_sum_proved (x y t : Nat) (b : Nat) (hb : b < t * x)
    (f : Fin (cc5DilutionColumnCount x y t) → Nat) :
    ∑ c ∈ d5lBlockColsSet_proved x y t b hb, f c =
      ∑ r : Fin 4,
        f (d5lBlockCol_proved x y t b r.val hb r.isLt) := by
  show ∑ c ∈ Finset.image
    (fun r : Fin 4 => d5lBlockCol_proved x y t b r.val hb r.isLt)
    Finset.univ, f c = _
  apply Finset.sum_image
  intro r1 _ r2 _ h
  have hval : 4 * b + r1.val = 4 * b + r2.val := congrArg Fin.val h
  exact Fin.ext (by omega)

/-- The summed block-column cards are bounded by the global column sum. -/
theorem d5lBlockSum_le_total_proved (x y t : Nat)
    (f : Fin (cc5DilutionColumnCount x y t) → Nat) :
    ∑ b : Fin (t * x), ∑ r : Fin 4,
        f (d5lBlockCol_proved x y t b.val r.val b.isLt r.isLt) ≤ ∑ c, f c := by
  have hpair : Set.PairwiseDisjoint
      ((Finset.univ : Finset (Fin (t * x))) : Set _)
      (fun b : Fin (t * x) =>
        d5lBlockColsSet_proved x y t b.val b.isLt) := by
    intro i _ j _ hne
    have hne' : i.val ≠ j.val := fun h => hne (Fin.ext h)
    exact d5lBlockColsSet_disjoint_proved x y t i.val j.val
      i.isLt j.isLt hne'
  have hsum : ∑ c ∈ Finset.univ.biUnion
      (fun b : Fin (t * x) =>
        d5lBlockColsSet_proved x y t b.val b.isLt), f c =
      ∑ b : Fin (t * x), ∑ r : Fin 4,
        f (d5lBlockCol_proved x y t b.val r.val b.isLt r.isLt) := by
    rw [Finset.sum_biUnion hpair]
    apply Finset.sum_congr rfl
    intro b _
    exact d5lBlockColsSet_sum_proved x y t b.val b.isLt f
  rw [← hsum]
  apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
  intro c _ _
  exact Nat.zero_le _

/-! ## Defect arithmetic -/

/-- The CC5 dilution defect is `22 * (t * x)`: scale `2` times
active defect `11`. -/
theorem cc5dilutionDefect_eq_22_proved (x t : Nat) :
    dilutionDefect cc5DilutionData x t = 22 * (t * x) := by
  simp only [dilutionDefect, cc5DilutionData]
  ring

/-! ## Per-block assembly from column families -/

/-- The active block assembled from a column-state family at `b`. -/
def d5lFamBlock_proved (x _y t : Nat)
    (Tfam : (b : Nat) → b < t * x → Fin 4 → D5LColMasks_proved)
    (b : Fin (t * x)) : D5LBlock_proved :=
  ⟨Tfam b.val b.isLt ⟨0, by omega⟩, Tfam b.val b.isLt ⟨1, by omega⟩,
    Tfam b.val b.isLt ⟨2, by omega⟩, Tfam b.val b.isLt ⟨3, by omega⟩⟩

/-- Every assembled family block is compatible, carries `22 <= units`
(canonical `d5lBlockUnits_ge22_proved` via `d5lActiveBlock_of_index_proved`),
and its lower charge is the four column charges. -/
theorem d5lFamBlock_compat_units_proved (x y t : Nat)
    [NeZero (cc5DilutionColumnCount x y t)]
    (M0 M1 M2 : Cubic.Matching.PerfectMatchingEdges (cc5DilutionGraph x y t))
    (Tfam : (b : Nat) → b < t * x → Fin 4 → D5LColMasks_proved)
    (hproj : ∀ (b : Nat) (hb : b < t * x) (r : Fin 4),
      (Tfam b hb r).a0 =
        d5lAMask_proved x y t M0
          (d5lBlockCol_proved x y t b r.val hb r.isLt) ∧
      (Tfam b hb r).a1 =
        d5lAMask_proved x y t M1
          (d5lBlockCol_proved x y t b r.val hb r.isLt) ∧
      (Tfam b hb r).a2 =
        d5lAMask_proved x y t M2
          (d5lBlockCol_proved x y t b r.val hb r.isLt) ∧
      (Tfam b hb r).b0 =
        d5lBMask_proved x y t M0
          (d5lBlockCol_proved x y t b r.val hb r.isLt) ∧
      (Tfam b hb r).b1 =
        d5lBMask_proved x y t M1
          (d5lBlockCol_proved x y t b r.val hb r.isLt) ∧
      (Tfam b hb r).b2 =
        d5lBMask_proved x y t M2
          (d5lBlockCol_proved x y t b r.val hb r.isLt))
    (hadm : ∀ (b : Nat) (hb : b < t * x) (r : Fin 4),
      d5lColAdm_proved (Tfam b hb r) = true)
    (b : Fin (t * x)) :
    d5lBlockCompat_proved (d5lFamBlock_proved x y t Tfam b) = true ∧
      (22 : Int) ≤ d5lBlockUnits_proved (d5lFamBlock_proved x y t Tfam b) ∧
      d5lBlockLower_proved (d5lFamBlock_proved x y t Tfam b) =
        d5lColCharge_proved (Tfam b.val b.isLt ⟨0, by omega⟩) +
        d5lColCharge_proved (Tfam b.val b.isLt ⟨1, by omega⟩) +
        d5lColCharge_proved (Tfam b.val b.isLt ⟨2, by omega⟩) +
        d5lColCharge_proved (Tfam b.val b.isLt ⟨3, by omega⟩) := by
  obtain ⟨h00, h01, h02, h03, h04, h05⟩ :=
    hproj b.val b.isLt ⟨0, by omega⟩
  obtain ⟨h10, h11, h12, h13, h14, h15⟩ :=
    hproj b.val b.isLt ⟨1, by omega⟩
  obtain ⟨h20, h21, h22, h23, h24, h25⟩ :=
    hproj b.val b.isLt ⟨2, by omega⟩
  obtain ⟨h30, h31, h32, h33, h34, h35⟩ :=
    hproj b.val b.isLt ⟨3, by omega⟩
  have a0 := hadm b.val b.isLt ⟨0, by omega⟩
  have a1 := hadm b.val b.isLt ⟨1, by omega⟩
  have a2 := hadm b.val b.isLt ⟨2, by omega⟩
  have a3 := hadm b.val b.isLt ⟨3, by omega⟩
  obtain ⟨B, rfl, hcompat, hu, hlow⟩ :=
    d5lActiveBlock_of_index_proved x y t M0 M1 M2 b.val b.isLt _ _ _ _
      h00 h01 h02 h03 h04 h05 h10 h11 h12 h13 h14 h15
      h20 h21 h22 h23 h24 h25 h30 h31 h32 h33 h34 h35
      a0 a1 a2 a3
  exact ⟨hcompat, hu, hlow⟩

/-! ## Main D5L-08 result: global uncovered lower bound -/

/-- Global summation: the `t * x` active blocks disjointly cover the
charged active columns; each block carries `22 <= units`
(`d5lBlockUnits_ge22_proved`); the summed units dominate the defect
`22 * (t * x) = dilutionDefect cc5DilutionData x t`.

Carried hypotheses: `hcharge` is the per-column finite-charge-to-card
domination (fed by `d5lColCharge_le_exact_proved` plus the still-open
internal/lane bit-word-to-card transfer); `hunits` is the summed
units-to-lower-charges estimate (outer-seam potential remainder). -/
theorem cc5DilutionGraph_uncovered_lower_proved (x y t : Nat)
    [NeZero (cc5DilutionColumnCount x y t)]
    (hx : 0 < x) (ht : 0 < t)
    (M0 M1 M2 : Cubic.Matching.PerfectMatchingEdges (cc5DilutionGraph x y t))
    (Tfam : (b : Nat) → b < t * x → Fin 4 → D5LColMasks_proved)
    (hproj : ∀ (b : Nat) (hb : b < t * x) (r : Fin 4),
      (Tfam b hb r).a0 =
        d5lAMask_proved x y t M0
          (d5lBlockCol_proved x y t b r.val hb r.isLt) ∧
      (Tfam b hb r).a1 =
        d5lAMask_proved x y t M1
          (d5lBlockCol_proved x y t b r.val hb r.isLt) ∧
      (Tfam b hb r).a2 =
        d5lAMask_proved x y t M2
          (d5lBlockCol_proved x y t b r.val hb r.isLt) ∧
      (Tfam b hb r).b0 =
        d5lBMask_proved x y t M0
          (d5lBlockCol_proved x y t b r.val hb r.isLt) ∧
      (Tfam b hb r).b1 =
        d5lBMask_proved x y t M1
          (d5lBlockCol_proved x y t b r.val hb r.isLt) ∧
      (Tfam b hb r).b2 =
        d5lBMask_proved x y t M2
          (d5lBlockCol_proved x y t b r.val hb r.isLt))
    (hadm : ∀ (b : Nat) (hb : b < t * x) (r : Fin 4),
      d5lColAdm_proved (Tfam b hb r) = true)
    (hcharge : ∀ (b : Nat) (hb : b < t * x) (r : Fin 4),
      d5lColCharge_proved (Tfam b hb r) ≤
        ((cc5D5LChargedCol_proved x y t
          (d5lBlockCol_proved x y t b r.val hb r.isLt)) \
          (M0.val ∪ M1.val ∪ M2.val)).card)
    (hunits : (∑ b : Fin (t * x),
        d5lBlockUnits_proved (d5lFamBlock_proved x y t Tfam b)) ≤
      (∑ b : Fin (t * x),
        ((d5lBlockLower_proved (d5lFamBlock_proved x y t Tfam b) : Nat) :
          Int))) :
    dilutionDefect cc5DilutionData x t ≤
      uncovered3Card (cc5DilutionGraph x y t) M0 M1 M2 := by
  have hBU : ∀ b : Fin (t * x),
      d5lBlockCompat_proved (d5lFamBlock_proved x y t Tfam b) = true ∧
      (22 : Int) ≤ d5lBlockUnits_proved (d5lFamBlock_proved x y t Tfam b) ∧
      d5lBlockLower_proved (d5lFamBlock_proved x y t Tfam b) =
        d5lColCharge_proved (Tfam b.val b.isLt ⟨0, by omega⟩) +
        d5lColCharge_proved (Tfam b.val b.isLt ⟨1, by omega⟩) +
        d5lColCharge_proved (Tfam b.val b.isLt ⟨2, by omega⟩) +
        d5lColCharge_proved (Tfam b.val b.isLt ⟨3, by omega⟩) :=
    fun b => d5lFamBlock_compat_units_proved x y t M0 M1 M2 Tfam hproj hadm b
  have h22 : (22 : Int) * ((t * x : Nat) : Int) ≤
      ∑ b : Fin (t * x),
        d5lBlockUnits_proved (d5lFamBlock_proved x y t Tfam b) := by
    have h := Finset.sum_le_sum
      (fun b (_ : b ∈ (Finset.univ : Finset (Fin (t * x)))) => (hBU b).2.1)
    have hcard : (∑ _b : Fin (t * x), (22 : Int)) =
        22 * ((t * x : Nat) : Int) := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul]
      ring
    rwa [hcard] at h
  have hlow : ((∑ b : Fin (t * x),
        d5lBlockLower_proved (d5lFamBlock_proved x y t Tfam b) : Nat) :
          Int) ≤
      ∑ b : Fin (t * x), ∑ r : Fin 4,
        (((cc5D5LChargedCol_proved x y t
          (d5lBlockCol_proved x y t b.val r.val b.isLt r.isLt) \
          (M0.val ∪ M1.val ∪ M2.val)).card : Nat) : Int) := by
    have hper : ∀ b : Fin (t * x),
        ((d5lBlockLower_proved (d5lFamBlock_proved x y t Tfam b) : Nat) :
          Int) ≤
        ∑ r : Fin 4, (((cc5D5LChargedCol_proved x y t
          (d5lBlockCol_proved x y t b.val r.val b.isLt r.isLt) \
          (M0.val ∪ M1.val ∪ M2.val)).card : Nat) : Int) := by
      intro b
      rw [(hBU b).2.2, Nat.cast_add, Nat.cast_add, Nat.cast_add,
        Fin.sum_univ_four]
      exact add_le_add
        (add_le_add
          (add_le_add (Nat.cast_le.mpr (hcharge _ _ ⟨0, by omega⟩))
            (Nat.cast_le.mpr (hcharge _ _ ⟨1, by omega⟩)))
          (Nat.cast_le.mpr (hcharge _ _ ⟨2, by omega⟩)))
        (Nat.cast_le.mpr (hcharge _ _ ⟨3, by omega⟩))
    have hsum := Finset.sum_le_sum
      (fun b (_ : b ∈ (Finset.univ : Finset (Fin (t * x)))) => hper b)
    rw [Nat.cast_sum]
    exact hsum
  have hcards : (∑ b : Fin (t * x), ∑ r : Fin 4,
        (((cc5D5LChargedCol_proved x y t
          (d5lBlockCol_proved x y t b.val r.val b.isLt r.isLt) \
          (M0.val ∪ M1.val ∪ M2.val)).card : Nat) : Int)) ≤
      ((∑ c, ((cc5D5LChargedCol_proved x y t c \
        (M0.val ∪ M1.val ∪ M2.val)).card)) : Int) := by
    have h := d5lBlockSum_le_total_proved x y t
      (fun c => ((cc5D5LChargedCol_proved x y t c \
        (M0.val ∪ M1.val ∪ M2.val)).card))
    calc (∑ b : Fin (t * x), ∑ r : Fin 4,
          (((cc5D5LChargedCol_proved x y t
            (d5lBlockCol_proved x y t b.val r.val b.isLt r.isLt) \
            (M0.val ∪ M1.val ∪ M2.val)).card : Nat) : Int))
        = (((∑ b : Fin (t * x), ∑ r : Fin 4,
          ((cc5D5LChargedCol_proved x y t
            (d5lBlockCol_proved x y t b.val r.val b.isLt r.isLt) \
            (M0.val ∪ M1.val ∪ M2.val)).card : Nat)) : Nat) : Int) := by
          rw [Nat.cast_sum]
          apply Finset.sum_congr rfl
          intro b _
          rw [Nat.cast_sum]
      _ ≤ (↑(∑ c, ((cc5D5LChargedCol_proved x y t c \
          (M0.val ∪ M1.val ∪ M2.val)).card)) : Int) :=
        Int.ofNat_le.mpr h
      _ = (∑ c, (((cc5D5LChargedCol_proved x y t c \
          (M0.val ∪ M1.val ∪ M2.val)).card : Nat)) : Int) :=
        Nat.cast_sum _ _
  have htot : ((∑ c, ((cc5D5LChargedCol_proved x y t c \
      (M0.val ∪ M1.val ∪ M2.val)).card)) : Int) =
      ((uncovered3Card (cc5DilutionGraph x y t) M0 M1 M2 : Nat) : Int) := by
    have h := cc5Dilution_uncovered_eq_sum_charged_proved x y t hx ht M0 M1 M2
    rw [← Nat.cast_sum, ← h]
  have hdef : ((dilutionDefect cc5DilutionData x t : Nat) : Int) =
      22 * ((t * x : Nat) : Int) := by
    rw [cc5dilutionDefect_eq_22_proved]
    simp only [Nat.cast_mul, Nat.cast_ofNat]
  have hcast : (∑ b : Fin (t * x),
        ((d5lBlockLower_proved (d5lFamBlock_proved x y t Tfam b) : Nat) :
          Int)) =
      ((∑ b : Fin (t * x),
        d5lBlockLower_proved (d5lFamBlock_proved x y t Tfam b) : Nat) :
        Int) :=
    (Nat.cast_sum _ _).symm
  have hchain : ((dilutionDefect cc5DilutionData x t : Nat) : Int) ≤
      ((uncovered3Card (cc5DilutionGraph x y t) M0 M1 M2 : Nat) : Int) := by
    omega
  exact Int.ofNat_le.mp hchain

/-- Canonical-count form: at `x = dilutionActiveCount`, `y =
dilutionNeutralCount`, the defect rewrites via `cc5_dilutionDefect_eq`
to `462 * t * (q - p)`. -/
theorem cc5DilutionGraph_uncovered_lower_atCounts_proved (p q t : Nat)
    [NeZero (cc5DilutionColumnCount (dilutionActiveCount cc5DilutionData p q)
      (dilutionNeutralCount cc5DilutionData p q) t)]
    (hx : 0 < dilutionActiveCount cc5DilutionData p q) (ht : 0 < t)
    (M0 M1 M2 : Cubic.Matching.PerfectMatchingEdges (cc5DilutionGraph
      (dilutionActiveCount cc5DilutionData p q)
      (dilutionNeutralCount cc5DilutionData p q) t))
    (Tfam : (b : Nat) →
      b < t * dilutionActiveCount cc5DilutionData p q → Fin 4 →
        D5LColMasks_proved)
    (hproj : ∀ (b : Nat)
      (hb : b < t * dilutionActiveCount cc5DilutionData p q) (r : Fin 4),
      (Tfam b hb r).a0 =
        d5lAMask_proved (dilutionActiveCount cc5DilutionData p q) (dilutionNeutralCount cc5DilutionData p q) t M0
          (d5lBlockCol_proved (dilutionActiveCount cc5DilutionData p q) (dilutionNeutralCount cc5DilutionData p q) t b r.val hb r.isLt) ∧
      (Tfam b hb r).a1 =
        d5lAMask_proved (dilutionActiveCount cc5DilutionData p q) (dilutionNeutralCount cc5DilutionData p q) t M1
          (d5lBlockCol_proved (dilutionActiveCount cc5DilutionData p q) (dilutionNeutralCount cc5DilutionData p q) t b r.val hb r.isLt) ∧
      (Tfam b hb r).a2 =
        d5lAMask_proved (dilutionActiveCount cc5DilutionData p q) (dilutionNeutralCount cc5DilutionData p q) t M2
          (d5lBlockCol_proved (dilutionActiveCount cc5DilutionData p q) (dilutionNeutralCount cc5DilutionData p q) t b r.val hb r.isLt) ∧
      (Tfam b hb r).b0 =
        d5lBMask_proved (dilutionActiveCount cc5DilutionData p q) (dilutionNeutralCount cc5DilutionData p q) t M0
          (d5lBlockCol_proved (dilutionActiveCount cc5DilutionData p q) (dilutionNeutralCount cc5DilutionData p q) t b r.val hb r.isLt) ∧
      (Tfam b hb r).b1 =
        d5lBMask_proved (dilutionActiveCount cc5DilutionData p q) (dilutionNeutralCount cc5DilutionData p q) t M1
          (d5lBlockCol_proved (dilutionActiveCount cc5DilutionData p q) (dilutionNeutralCount cc5DilutionData p q) t b r.val hb r.isLt) ∧
      (Tfam b hb r).b2 =
        d5lBMask_proved (dilutionActiveCount cc5DilutionData p q) (dilutionNeutralCount cc5DilutionData p q) t M2
          (d5lBlockCol_proved (dilutionActiveCount cc5DilutionData p q) (dilutionNeutralCount cc5DilutionData p q) t b r.val hb r.isLt))
    (hadm : ∀ (b : Nat)
      (hb : b < t * dilutionActiveCount cc5DilutionData p q) (r : Fin 4),
      d5lColAdm_proved (Tfam b hb r) = true)
    (hcharge : ∀ (b : Nat)
      (hb : b < t * dilutionActiveCount cc5DilutionData p q) (r : Fin 4),
      d5lColCharge_proved (Tfam b hb r) ≤
        ((cc5D5LChargedCol_proved (dilutionActiveCount cc5DilutionData p q) (dilutionNeutralCount cc5DilutionData p q) t
          (d5lBlockCol_proved (dilutionActiveCount cc5DilutionData p q) (dilutionNeutralCount cc5DilutionData p q) t b r.val hb r.isLt)) \
          (M0.val ∪ M1.val ∪ M2.val)).card)
    (hunits : (∑ b : Fin (t * dilutionActiveCount cc5DilutionData p q),
        d5lBlockUnits_proved (d5lFamBlock_proved (dilutionActiveCount cc5DilutionData p q) (dilutionNeutralCount cc5DilutionData p q) t Tfam b)) ≤
      (∑ b : Fin (t * dilutionActiveCount cc5DilutionData p q),
        ((d5lBlockLower_proved (d5lFamBlock_proved (dilutionActiveCount cc5DilutionData p q) (dilutionNeutralCount cc5DilutionData p q) t Tfam b) : Nat) :
          Int))) :
    462 * t * (q - p) ≤ uncovered3Card (cc5DilutionGraph
      (dilutionActiveCount cc5DilutionData p q)
      (dilutionNeutralCount cc5DilutionData p q) t) M0 M1 M2 := by
  have h := cc5DilutionGraph_uncovered_lower_proved _ _ _ hx ht M0 M1 M2
    Tfam hproj hadm hcharge hunits
  rw [cc5_dilutionDefect_eq] at h
  exact h
















end D5LGlobalSummation

end SnarkBounds
