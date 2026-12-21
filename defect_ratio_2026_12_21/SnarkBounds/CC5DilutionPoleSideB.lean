module

public import SnarkBounds.CC5DilutionMatchingState
public import Cubic.Matching.External.Edmonds
public import SnarkBounds.CC5PoleValid

@[expose] public section


namespace SnarkBounds

open Finset SimpleGraph

/-! # D5L-02B: side-B pole restriction validity (CC5 dilution)

For one global perfect matching `M` of `cc5DilutionGraph x y t` and one
active column `c` (`cc5DilutionWord x y t c = .active`), we define the
side-B internal 35-bit edge word and the five-bit exposure mask, then prove
`isDPoleMatchingValid = true` from exact global incidence and the
internal/external neighbour partition in `CC5DilutionMatchingState`.

Terminal order (matched exactly, not by symmetry): the exposure mask uses
`certTerminalBitIndex` order `u = 0, v = 1, w = 2, x = 3, y = 4`, i.e. mask
value `(if Bu then 1 else 0) ||| (if Bv then 2 else 0) ||| (if Bw then 4 else 0)
||| (if Bx then 8 else 0) ||| (if By then 16 else 0)` where `Bs` is the
membership of the side-B external edge `d5lExtEdge_proved x y t c .B s` in
`M`.  The side-B external identities used explicitly are: `B.u` outgoing
lane 3 (`d5lExtEdge_out3_proved`), `B.v` previous-column lane 0
(`d5lExtEdge_in0_proved`), `B.w` rung (`d5lExtEdge_rungB_proved`), `B.x`
previous-column lane 1 (`d5lExtEdge_in1_proved`), `B.y` outgoing lane 2
(`d5lExtEdge_out2_proved`).  The internal edge-bit order is `certEdgePairs`
row order via `certEdgeFun`, transported to side B by the active cast.

This is the side-B analogue of D5L-02A, proved directly (no symmetry
appeal).  It never cites the canonical uncovered lower bound or its defect
wrapper. -/

/-- Side-B embedding of a `D` vertex into an active column `c`. -/
def d5lBEmb_proved (x y t : Nat) (c : Fin (cc5DilutionColumnCount x y t))
    (hk : cc5DilutionWord x y t c = .active) (a : DVertexCC5) :
    CC5DilutionVertex x y t :=
  ⟨c, .B, cc5DilutionActiveCast hk a⟩

/-- The side-B embedding is injective. -/
theorem d5lBEmb_injective_proved (x y t : Nat)
    (c : Fin (cc5DilutionColumnCount x y t))
    (hk : cc5DilutionWord x y t c = .active) :
    Function.Injective (d5lBEmb_proved x y t c hk) := by
  intro a b h
  have hpair : (CC5Side.B, cc5DilutionActiveCast hk a) =
      (CC5Side.B, cc5DilutionActiveCast hk b) :=
    eq_of_heq (PSigma.mk.inj h).2
  have hcast : cc5DilutionActiveCast hk a = cc5DilutionActiveCast hk b :=
    congrArg Prod.snd hpair
  exact cc5DilutionActiveCast_injective hk hcast

/-- Side-B internal edge of certificate row `k` at active column `c`. -/
def d5lBEdge_proved (x y t : Nat) (c : Fin (cc5DilutionColumnCount x y t))
    (hk : cc5DilutionWord x y t c = .active) (k : Fin 35) :
    Sym2 (CC5DilutionVertex x y t) :=
  Sym2.map (d5lBEmb_proved x y t c hk) (certEdgeFun k)

/-- The side-B row map is injective. -/
theorem d5lBEdge_injective_proved (x y t : Nat)
    (c : Fin (cc5DilutionColumnCount x y t))
    (hk : cc5DilutionWord x y t c = .active) :
    Function.Injective (d5lBEdge_proved x y t c hk) := by
  intro k1 k2 h
  have hmap : Function.Injective (Sym2.map (d5lBEmb_proved x y t c hk)) := by
    intro e1 e2 he
    obtain ⟨a, b, rfl⟩ := sym2_exists e1
    obtain ⟨c2, d, rfl⟩ := sym2_exists e2
    rw [Sym2.map_mk, Sym2.map_mk, Sym2.eq_iff] at he
    rcases he with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · have ha : a = c2 := d5lBEmb_injective_proved x y t c hk h1
      have hb : b = d := d5lBEmb_injective_proved x y t c hk h2
      rw [ha, hb]
    · have ha : a = d := d5lBEmb_injective_proved x y t c hk h1
      have hb : b = c2 := d5lBEmb_injective_proved x y t c hk h2
      rw [ha, hb, Sym2.eq_swap]
  exact certEdgeFun_injective (hmap h)

/-- Side-B selection bit of row `k`: true iff the internal edge lies in `M`. -/
def d5lBSel_proved (x y t : Nat)
    (M : Cubic.Matching.PerfectMatchingEdges (cc5DilutionGraph x y t))
    (c : Fin (cc5DilutionColumnCount x y t))
    (hk : cc5DilutionWord x y t c = .active) (k : Fin 35) : Bool :=
  decide (d5lBEdge_proved x y t c hk k ∈ M.val)

/-- Side-B internal edge word as a `Nat` bitmask over rows `0..34`
(`certEdgePairs` order). -/
def d5lBNat_proved (x y t : Nat)
    (M : Cubic.Matching.PerfectMatchingEdges (cc5DilutionGraph x y t))
    (c : Fin (cc5DilutionColumnCount x y t))
    (hk : cc5DilutionWord x y t c = .active) : Nat :=
  (List.finRange 35).foldl
    (fun acc k => if d5lBSel_proved x y t M c hk k then acc ||| 2 ^ k.val else acc) 0

/-- Side-B internal edge word as `UInt64` bits. -/
def d5lBBits_proved (x y t : Nat)
    (M : Cubic.Matching.PerfectMatchingEdges (cc5DilutionGraph x y t))
    (c : Fin (cc5DilutionColumnCount x y t))
    (hk : cc5DilutionWord x y t c = .active) : UInt64 :=
  UInt64.ofNat (d5lBNat_proved x y t M c hk)

/-- Side-B exposure mask in exact terminal order
`u = 0, v = 1, w = 2, x = 3, y = 4` (`certTerminalBitIndex`).
Bit set means the side-B external edge at that terminal lies in `M`:
`B.u` is outgoing lane 3, `B.v` is previous-column lane 0, `B.w` is the rung,
`B.x` is previous-column lane 1, `B.y` is outgoing lane 2. -/
def d5lBMask_proved (x y t : Nat) [NeZero (cc5DilutionColumnCount x y t)]
    (M : Cubic.Matching.PerfectMatchingEdges (cc5DilutionGraph x y t))
    (c : Fin (cc5DilutionColumnCount x y t)) : UInt32 :=
  (if decide (d5lExtEdge_proved x y t c .B .u ∈ M.val) then 1 else 0) |||
  (if decide (d5lExtEdge_proved x y t c .B .v ∈ M.val) then 2 else 0) |||
  (if decide (d5lExtEdge_proved x y t c .B .w ∈ M.val) then 4 else 0) |||
  (if decide (d5lExtEdge_proved x y t c .B .x ∈ M.val) then 8 else 0) |||
  (if decide (d5lExtEdge_proved x y t c .B .y ∈ M.val) then 16 else 0)

/-- Exact terminal bit indices used by the side-B mask. -/
theorem d5lBBitIndex_proved :
    (certTerminalBitIndex .u = 0) ∧ (certTerminalBitIndex .v = 1) ∧
    (certTerminalBitIndex .w = 2) ∧ (certTerminalBitIndex .x = 3) ∧
    (certTerminalBitIndex .y = 4) := by
  refine ⟨rfl, rfl, rfl, rfl, rfl⟩

/-- The side-B mask reads back the external membership at every terminal. -/
theorem d5lBMaskBit_proved (x y t : Nat) [NeZero (cc5DilutionColumnCount x y t)]
    (M : Cubic.Matching.PerfectMatchingEdges (cc5DilutionGraph x y t))
    (c : Fin (cc5DilutionColumnCount x y t)) (s : DTerminal) :
    d5lMaskBit_proved (d5lBMask_proved x y t M c) s =
      decide (d5lExtEdge_proved x y t c .B s ∈ M.val) := by
  have hu : (certTerminalBitIndex .u).val.toUInt32 = (0 : UInt32) := rfl
  have hv : (certTerminalBitIndex .v).val.toUInt32 = (1 : UInt32) := rfl
  have hw : (certTerminalBitIndex .w).val.toUInt32 = (2 : UInt32) := rfl
  have hx : (certTerminalBitIndex .x).val.toUInt32 = (3 : UInt32) := rfl
  have hy : (certTerminalBitIndex .y).val.toUInt32 = (4 : UInt32) := rfl
  fin_cases s
  · simp only [d5lMaskBit_proved, hu]
    unfold d5lBMask_proved
    generalize decide (d5lExtEdge_proved x y t c .B .u ∈ M.val) = bu
    generalize decide (d5lExtEdge_proved x y t c .B .v ∈ M.val) = bv
    generalize decide (d5lExtEdge_proved x y t c .B .w ∈ M.val) = bw
    generalize decide (d5lExtEdge_proved x y t c .B .x ∈ M.val) = bx
    generalize decide (d5lExtEdge_proved x y t c .B .y ∈ M.val) = by_
    cases bu <;> cases bv <;> cases bw <;> cases bx <;> cases by_ <;> decide
  · simp only [d5lMaskBit_proved, hv]
    unfold d5lBMask_proved
    generalize decide (d5lExtEdge_proved x y t c .B .u ∈ M.val) = bu
    generalize decide (d5lExtEdge_proved x y t c .B .v ∈ M.val) = bv
    generalize decide (d5lExtEdge_proved x y t c .B .w ∈ M.val) = bw
    generalize decide (d5lExtEdge_proved x y t c .B .x ∈ M.val) = bx
    generalize decide (d5lExtEdge_proved x y t c .B .y ∈ M.val) = by_
    cases bu <;> cases bv <;> cases bw <;> cases bx <;> cases by_ <;> decide
  · simp only [d5lMaskBit_proved, hw]
    unfold d5lBMask_proved
    generalize decide (d5lExtEdge_proved x y t c .B .u ∈ M.val) = bu
    generalize decide (d5lExtEdge_proved x y t c .B .v ∈ M.val) = bv
    generalize decide (d5lExtEdge_proved x y t c .B .w ∈ M.val) = bw
    generalize decide (d5lExtEdge_proved x y t c .B .x ∈ M.val) = bx
    generalize decide (d5lExtEdge_proved x y t c .B .y ∈ M.val) = by_
    cases bu <;> cases bv <;> cases bw <;> cases bx <;> cases by_ <;> decide
  · simp only [d5lMaskBit_proved, hx]
    unfold d5lBMask_proved
    generalize decide (d5lExtEdge_proved x y t c .B .u ∈ M.val) = bu
    generalize decide (d5lExtEdge_proved x y t c .B .v ∈ M.val) = bv
    generalize decide (d5lExtEdge_proved x y t c .B .w ∈ M.val) = bw
    generalize decide (d5lExtEdge_proved x y t c .B .x ∈ M.val) = bx
    generalize decide (d5lExtEdge_proved x y t c .B .y ∈ M.val) = by_
    cases bu <;> cases bv <;> cases bw <;> cases bx <;> cases by_ <;> decide
  · simp only [d5lMaskBit_proved, hy]
    unfold d5lBMask_proved
    generalize decide (d5lExtEdge_proved x y t c .B .u ∈ M.val) = bu
    generalize decide (d5lExtEdge_proved x y t c .B .v ∈ M.val) = bv
    generalize decide (d5lExtEdge_proved x y t c .B .w ∈ M.val) = bw
    generalize decide (d5lExtEdge_proved x y t c .B .x ∈ M.val) = bx
    generalize decide (d5lExtEdge_proved x y t c .B .y ∈ M.val) = by_
    cases bu <;> cases bv <;> cases bw <;> cases bx <;> cases by_ <;> decide

/-- Side-B `w` mask bit equals rung membership (via `d5lExtEdge_rungB`). -/
theorem d5lBMaskBw_rung_proved (x y t : Nat)
    [NeZero (cc5DilutionColumnCount x y t)]
    (M : Cubic.Matching.PerfectMatchingEdges (cc5DilutionGraph x y t))
    (c : Fin (cc5DilutionColumnCount x y t)) :
    d5lMaskBit_proved (d5lBMask_proved x y t M c) .w =
      decide (cc5DilutionRungEdge x y t c ∈ M.val) := by
  rw [d5lBMaskBit_proved, d5lExtEdge_rungB_proved]

/-- Side-B `u` mask bit equals outgoing lane-3 membership. -/
theorem d5lBMaskBu_lane3_proved (x y t : Nat)
    [NeZero (cc5DilutionColumnCount x y t)]
    (M : Cubic.Matching.PerfectMatchingEdges (cc5DilutionGraph x y t))
    (c : Fin (cc5DilutionColumnCount x y t)) :
    d5lMaskBit_proved (d5lBMask_proved x y t M c) .u =
      decide (cc5DilutionLaneEdge x y t c 3 ∈ M.val) := by
  rw [d5lBMaskBit_proved, d5lExtEdge_out3_proved]

/-- Side-B `y` mask bit equals outgoing lane-2 membership. -/
theorem d5lBMaskBy_lane2_proved (x y t : Nat)
    [NeZero (cc5DilutionColumnCount x y t)]
    (M : Cubic.Matching.PerfectMatchingEdges (cc5DilutionGraph x y t))
    (c : Fin (cc5DilutionColumnCount x y t)) :
    d5lMaskBit_proved (d5lBMask_proved x y t M c) .y =
      decide (cc5DilutionLaneEdge x y t c 2 ∈ M.val) := by
  rw [d5lBMaskBit_proved, d5lExtEdge_out2_proved]

/-- Side-B `v` mask bit equals previous-column lane-0 membership. -/
theorem d5lBMaskBv_in0_proved (x y t : Nat)
    [NeZero (cc5DilutionColumnCount x y t)]
    (M : Cubic.Matching.PerfectMatchingEdges (cc5DilutionGraph x y t))
    (c : Fin (cc5DilutionColumnCount x y t)) :
    d5lMaskBit_proved (d5lBMask_proved x y t M c) .v =
      decide (cc5DilutionLaneEdge x y t (cc5DilutionPrev x y t c) 0 ∈ M.val) := by
  rw [d5lBMaskBit_proved, d5lExtEdge_in0_proved]

/-- Side-B `x` mask bit equals previous-column lane-1 membership. -/
theorem d5lBMaskBx_in1_proved (x y t : Nat)
    [NeZero (cc5DilutionColumnCount x y t)]
    (M : Cubic.Matching.PerfectMatchingEdges (cc5DilutionGraph x y t))
    (c : Fin (cc5DilutionColumnCount x y t)) :
    d5lMaskBit_proved (d5lBMask_proved x y t M c) .x =
      decide (cc5DilutionLaneEdge x y t (cc5DilutionPrev x y t c) 1 ∈ M.val) := by
  rw [d5lBMaskBit_proved, d5lExtEdge_in1_proved]

/-! ## Side-B edge-bit reflection (`certEdgePairs` order) -/

/-- `Nat` bit read of the side-B word: bit `j` is set iff some selected row
has index `j`. Reuses the generic fold transfer `pv_foldl_testBit`. -/
theorem d5lBNat_testBit_proved (x y t : Nat)
    (M : Cubic.Matching.PerfectMatchingEdges (cc5DilutionGraph x y t))
    (c : Fin (cc5DilutionColumnCount x y t))
    (hk : cc5DilutionWord x y t c = .active) (j : Nat) :
    ((d5lBNat_proved x y t M c hk).testBit j = true) ↔
      (∃ k : Fin 35, d5lBSel_proved x y t M c hk k = true ∧ k.val = j) := by
  have hfold : (fun acc k => if d5lBSel_proved x y t M c hk k then acc ||| 2 ^ k.val else acc) =
      (fun acc k => if d5lBSel_proved x y t M c hk k = true then acc ||| 2 ^ k.val else acc) := by
    funext acc k
    by_cases h : d5lBSel_proved x y t M c hk k = true <;> simp [h]
  rw [d5lBNat_proved, hfold, pv_foldl_testBit, Nat.zero_testBit]
  constructor
  · rintro (hfalse | ⟨k, hkMem, h1, h2⟩)
    · exact absurd hfalse (by decide)
    · exact ⟨k, h1, h2⟩
  · rintro ⟨k, h1, h2⟩
    exact Or.inr ⟨k, List.mem_finRange k, h1, h2⟩

/-- `UInt64.ofNat` preserves `testBit` below `2 ^ 64`. -/
theorem d5lBOfNat_tb_proved (m k : Nat) (hk : k < 64) :
    ((UInt64.ofNat m).toNat.testBit k = true) ↔ (m.testBit k = true) := by
  rw [UInt64.toNat_ofNat', Nat.testBit_mod_two_pow]
  simp [hk]

/-- Side-B row test in `!= 0` form: bit `k` of the word is set iff row `k`
is selected (`certEdgePairs` order). Reuses `pv_uint64_test_iff`. -/
theorem d5lBRow_ne0_proved (x y t : Nat)
    (M : Cubic.Matching.PerfectMatchingEdges (cc5DilutionGraph x y t))
    (c : Fin (cc5DilutionColumnCount x y t))
    (hk : cc5DilutionWord x y t c = .active) (k : Fin 35) :
    (((((d5lBBits_proved x y t M c hk >>> k.val.toUInt64) &&& (1 : UInt64))) != 0) =
      true) ↔
      (d5lBSel_proved x y t M c hk k = true) := by
  have hk64 : k.val < 64 := by omega
  rw [pv_uint64_test_iff _ k.val hk64, d5lBBits_proved,
    d5lBOfNat_tb_proved _ _ hk64, d5lBNat_testBit_proved]
  constructor
  · rintro ⟨k', h1, h2⟩
    have heq : k' = k := Fin.ext h2
    rw [heq] at h1
    exact h1
  · intro h
    exact ⟨k, h, rfl⟩

/-- Certificate pair values are valid `Fin 25` indices (closed check,
side-B copy). -/
theorem d5lBCertVals_lt_proved : ∀ p ∈ certEdgePairs, p.1 < 25 ∧ p.2 < 25 := by
  decide

/-- One-row increment of the side-B degree loop, mirroring
`vertexDegreeInMatching`. -/
def d5lBIncr_proved (v : Fin 25) (bits : UInt64) (a : Nat) : Nat :=
  if (((bits >>> a.toUInt64) &&& (1 : UInt64)) != 0) = true then
    match certEdgePairs[a]? with
    | some (p1, p2) => if (v.val == p1 || v.val == p2) = true then 1 else 0
    | none => 0
  else 0

/-- The executable degree loop equals the `d5lBIncr_proved` sum
(side-B copy of `pv_loop_eq`). -/
theorem d5lBLoop_eq_proved (v : Fin 25) (bits : UInt64) (d s : Nat)
    (hsd : s + d = 35) (b : Nat) (h1 : (s - 0) % 1 = 0) (h2 : 0 ≤ s) :
    ForIn.forIn (m := Id) (List.range' s d)
      b
      (fun a r =>
        if (bits >>> a.toUInt64 &&& 1 != 0) = true then
          match certEdgePairs[a]? with
          | some (a, b) =>
            if (v.val == a || v.val == b) = true then
              pure (ForInStep.yield (r + 1))
            else
              pure (ForInStep.yield r)
          | none =>
            pure (ForInStep.yield r)
        else
          pure (ForInStep.yield r))
      = b + ∑ i ∈ Finset.Ico s 35, d5lBIncr_proved v bits i := by
  induction d generalizing s b h1 h2 with
  | zero =>
    have hs35 : s = 35 := by omega
    subst hs35
    rw [List.range'_zero, List.forIn_nil]
    have hempty : Finset.Ico 35 35 = ∅ := by decide
    rw [hempty, Finset.sum_empty, add_zero]
    rfl
  | succ d ih =>
    have hlt : s < 35 := by omega
    rw [List.range'_succ, List.forIn_cons]
    have hsplit : ∑ i ∈ Finset.Ico s 35, d5lBIncr_proved v bits i
        = d5lBIncr_proved v bits s + ∑ i ∈ Finset.Ico (s + 1) 35, d5lBIncr_proved v bits i := by
      have hins : Finset.Ico s 35 = insert s (Finset.Ico (s + 1) 35) := by
        ext x
        simp only [Finset.mem_Ico, Finset.mem_insert]
        omega
      rw [hins, Finset.sum_insert (by
        intro h
        rw [Finset.mem_Ico] at h
        omega)]
    by_cases ht : ((bits >>> s.toUInt64 &&& 1 != 0) = true)
    · rw [ite_eq_left ht]
      cases hget : certEdgePairs[s]? with
      | none =>
        simp only [pure_bind]
        have hincr : d5lBIncr_proved v bits s = 0 := by
          simp only [d5lBIncr_proved, ite_eq_left ht, hget]
        rw [hsplit, hincr, ih (s + 1) (by omega) _ (by omega) (by omega)]
        ac_rfl
      | some p =>
        obtain ⟨p1, p2⟩ := p
        dsimp only
        by_cases hi : ((v.val == p1 || v.val == p2) = true)
        · rw [ite_eq_left hi]
          simp only [pure_bind]
          have hincr : d5lBIncr_proved v bits s = 1 := by
            simp only [d5lBIncr_proved, ite_eq_left ht, hget, ite_eq_left hi]
          rw [hsplit, hincr, ih (s + 1) (by omega) _ (by omega) (by omega)]
          ac_rfl
        · rw [ite_eq_right hi]
          simp only [pure_bind]
          have hincr : d5lBIncr_proved v bits s = 0 := by
            simp only [d5lBIncr_proved, ite_eq_left ht, hget, ite_eq_right hi]
          rw [hsplit, hincr, ih (s + 1) (by omega) _ (by omega) (by omega)]
          ac_rfl
    · rw [ite_eq_right ht]
      simp only [pure_bind]
      have hincr : d5lBIncr_proved v bits s = 0 := by
        simp only [d5lBIncr_proved, ite_eq_right ht]
      rw [hsplit, hincr, ih (s + 1) (by omega) _ (by omega) (by omega)]
      ac_rfl

/-- The executable `vertexDegreeInMatching` equals the side-B incr sum. -/
theorem d5lBDeg_eq_sum_proved (v : Fin 25) (x y t : Nat)
    (M : Cubic.Matching.PerfectMatchingEdges (cc5DilutionGraph x y t))
    (c : Fin (cc5DilutionColumnCount x y t))
    (hk : cc5DilutionWord x y t c = .active) :
    vertexDegreeInMatching v (d5lBBits_proved x y t M c hk) =
      ∑ i ∈ Finset.range 35, d5lBIncr_proved v (d5lBBits_proved x y t M c hk) i := by
  have h := d5lBLoop_eq_proved v (d5lBBits_proved x y t M c hk) 35 0 (by omega) 0
    (Nat.mod_one _) (Nat.zero_le _)
  rw [Nat.Ico_zero_eq_range, Nat.zero_add] at h
  simp only [vertexDegreeInMatching, Std.Legacy.Range.forIn_eq_forIn_range',
    bind_pure] at h ⊢
  exact h

/-- Side-B row incidence: the `(==)` test at the certificate pair of `k`
holds iff the embedded vertex lies in the row edge. -/
theorem d5lBTouchesMem_proved (x y t : Nat)
    (c : Fin (cc5DilutionColumnCount x y t))
    (hk : cc5DilutionWord x y t c = .active) (k : Fin 35) (v : Fin 25)
    (a b : Nat) (ha : a < 25) (hb : b < 25)
    (hget : certEdgePairs[k.val]? = some (a, b)) :
    (((v.val == a || v.val == b)) = true) ↔
      (d5lBEmb_proved x y t c hk v ∈ d5lBEdge_proved x y t c hk k) := by
  have hfun := pv_certEdgeFun_eq k.val k.isLt a b hget
  have heq : (⟨k.val, k.isLt⟩ : Fin 35) = k := Fin.ext rfl
  rw [heq] at hfun
  have hcastA : (Fin.ofNat 25 a).val = a := by
    change a % 25 = a
    exact Nat.mod_eq_of_lt ha
  have hcastB : (Fin.ofNat 25 b).val = b := by
    change b % 25 = b
    exact Nat.mod_eq_of_lt hb
  simp only [d5lBEdge_proved, hfun, Sym2.map_mk, Sym2.mem_iff]
  constructor
  · intro h
    rw [Bool.or_eq_true, beq_iff_eq, beq_iff_eq] at h
    rcases h with h | h
    · left
      have hveq : v = Fin.ofNat 25 a := by
        rw [Fin.ext_iff, hcastA]
        exact h
      exact congrArg (d5lBEmb_proved x y t c hk) hveq
    · right
      have hveq : v = Fin.ofNat 25 b := by
        rw [Fin.ext_iff, hcastB]
        exact h
      exact congrArg (d5lBEmb_proved x y t c hk) hveq
  · rintro (h | h)
    · rw [Bool.or_eq_true]
      left
      have hinj := d5lBEmb_injective_proved x y t c hk h
      rw [Fin.ext_iff, hcastA] at hinj
      exact beq_iff_eq.mpr hinj
    · rw [Bool.or_eq_true]
      right
      have hinj := d5lBEmb_injective_proved x y t c hk h
      rw [Fin.ext_iff, hcastB] at hinj
      exact beq_iff_eq.mpr hinj

/-! ## Side-B selected rows and expected degrees -/

/-- Active-kind adjacency transport (both directions), proved by
generalizing the kind so `subst` applies. Forward is
`cc5DilutionActiveCast_adj`; reverse is needed for row extraction. -/
theorem d5lBActiveAdj_proved (k : CC5DilutionKind) (hk : k = .active)
    (a b : DVertexCC5) :
    (cc5DilutionLocalGraph k).Adj (cc5DilutionActiveCast hk a)
      (cc5DilutionActiveCast hk b) ↔ dGraph.Adj a b := by
  cases hk
  rfl

/-- Every side-B certificate row lies in the internal side image. -/
theorem d5lBEdge_mem_internal_proved (x y t : Nat)
    (c : Fin (cc5DilutionColumnCount x y t))
    (hk : cc5DilutionWord x y t c = .active) (k : Fin 35) :
    d5lBEdge_proved x y t c hk k ∈ cc5D5LInternalSide_proved x y t c .B := by
  obtain ⟨a, b, hfun⟩ := sym2_exists (certEdgeFun k)
  have hab : s(a, b) ∈ dInternalEdges := hfun ▸ certEdgeFun_mem k
  have hadj : dGraph.Adj a b := (dGraph_adj_iff a b).mpr hab
  have hadjL : (cc5DilutionLocalGraph (cc5DilutionWord x y t c)).Adj
      (cc5DilutionActiveCast hk a) (cc5DilutionActiveCast hk b) :=
    cc5DilutionActiveCast_adj hk hadj
  have hmem : s(cc5DilutionActiveCast hk a, cc5DilutionActiveCast hk b) ∈
      (cc5DilutionLocalGraph (cc5DilutionWord x y t c)).edgeFinset := by
    rw [mem_edgeFinset, mem_edgeSet]
    exact hadjL
  have himg := cc5D5LInternalSide_mem_proved x y t c .B _ _ hmem
  have heq : d5lBEdge_proved x y t c hk k =
      s(cc5D5LLocalEmb_proved x y t c .B (cc5DilutionActiveCast hk a),
        cc5D5LLocalEmb_proved x y t c .B (cc5DilutionActiveCast hk b)) := by
    simp [d5lBEdge_proved, hfun, cc5D5LLocalEmb_proved,
      d5lBEmb_proved]
  rw [heq]
  exact himg

/-- A global vertex in column `c` on side B comes from some `D` vertex. -/
theorem d5lBEmb_surj_proved (x y t : Nat)
    (c : Fin (cc5DilutionColumnCount x y t))
    (hk : cc5DilutionWord x y t c = .active)
    (w : CC5DilutionVertex x y t) (h1 : w.1 = c) (h2 : w.2.1 = .B) :
    ∃ vv : DVertexCC5, d5lBEmb_proved x y t c hk vv = w := by
  obtain ⟨i, side, u⟩ := w
  simp at h1 h2
  subst h1
  subst h2
  obtain ⟨vv, hvv⟩ := cc5DilutionActiveCast_surjective hk u
  refine ⟨vv, ?_⟩
  rw [d5lBEmb_proved]
  exact congrArg (fun z => (⟨i, z⟩ : CC5DilutionVertex x y t))
    (congrArg (fun z => (CC5Side.B, z)) hvv)

/-- Side-B terminal vertex equals the side-B embedding of the `D` terminal. -/
theorem d5lBTermV_eq_proved (x y t : Nat)
    (c : Fin (cc5DilutionColumnCount x y t))
    (hk : cc5DilutionWord x y t c = .active) (s : DTerminal) :
    d5lTermV_proved x y t c .B s = d5lBEmb_proved x y t c hk (dTerminalVertex s) := by
  simp [d5lTermV_proved, d5lBEmb_proved,
    ← cc5DilutionActiveCast_terminal hk s]

/-- An internal side-B matching edge incident to an embedded vertex comes
from a unique certificate row. Uses the internal/external partition only
through `d5lInternalSide_endpoints_proved` (both endpoints in column/side)
and the active-cast roundtrip. -/
theorem d5lBRow_of_internal_incident_proved (x y t : Nat)
    (c : Fin (cc5DilutionColumnCount x y t))
    (hk : cc5DilutionWord x y t c = .active)
    (vv : DVertexCC5) (e : Sym2 (CC5DilutionVertex x y t))
    (heI : e ∈ cc5D5LInternalSide_proved x y t c .B)
    (hv : d5lBEmb_proved x y t c hk vv ∈ e) :
    ∃ k : Fin 35, d5lBEdge_proved x y t c hk k = e ∧
      d5lBEmb_proved x y t c hk vv ∈ d5lBEdge_proved x y t c hk k := by
  unfold cc5D5LInternalSide_proved at heI
  rw [Finset.mem_image] at heI
  obtain ⟨e0, he0, rfl⟩ := heI
  obtain ⟨a0, b0, rfl⟩ := sym2_exists e0
  have he0A : (cc5DilutionLocalGraph (cc5DilutionWord x y t c)).Adj a0 b0 := by
    rw [← mem_edgeSet, ← mem_edgeFinset]
    exact he0
  obtain ⟨aa, haa⟩ := cc5DilutionActiveCast_surjective hk a0
  obtain ⟨bb, hbb⟩ := cc5DilutionActiveCast_surjective hk b0
  have hadjD : dGraph.Adj aa bb := by
    have h := he0A
    rw [← haa, ← hbb] at h
    exact ((d5lBActiveAdj_proved _ hk aa bb).mp h)
  have hmemD : s(aa, bb) ∈ dInternalEdges := (dGraph_adj_iff aa bb).mp hadjD
  have himg : s(aa, bb) ∈ (Finset.univ : Finset (Fin 35)).image certEdgeFun := by
    rw [certEdgeFun_image_eq]
    exact hmemD
  obtain ⟨k, _, hkEq⟩ := Finset.mem_image.mp himg
  refine ⟨k, ?_, ?_⟩
  · have heB : d5lBEdge_proved x y t c hk k =
        s((⟨c, .B, a0⟩ : CC5DilutionVertex x y t),
          (⟨c, .B, b0⟩ : CC5DilutionVertex x y t)) := by
      simp only [d5lBEdge_proved, hkEq, Sym2.map_mk, d5lBEmb_proved,
        haa, hbb]
    have hmap : Sym2.map (cc5D5LLocalEmb_proved x y t c .B) s(a0, b0) =
        s((⟨c, .B, a0⟩ : CC5DilutionVertex x y t),
          (⟨c, .B, b0⟩ : CC5DilutionVertex x y t)) := by
      simp [cc5D5LLocalEmb_proved]
    rw [heB, hmap]
  · have heB : d5lBEdge_proved x y t c hk k =
        s((⟨c, .B, a0⟩ : CC5DilutionVertex x y t),
          (⟨c, .B, b0⟩ : CC5DilutionVertex x y t)) := by
      simp only [d5lBEdge_proved, hkEq, Sym2.map_mk, d5lBEmb_proved,
        haa, hbb]
    rw [heB]
    have hmap : Sym2.map (cc5D5LLocalEmb_proved x y t c .B) s(a0, b0) =
        s((⟨c, .B, a0⟩ : CC5DilutionVertex x y t),
          (⟨c, .B, b0⟩ : CC5DilutionVertex x y t)) := by
      simp [cc5D5LLocalEmb_proved]
    rw [hmap] at hv
    exact hv

/-- Selected side-B rows at `v`: rows whose internal edge lies in `M` and
touches the embedded vertex. -/
def d5lBSelAt_proved (x y t : Nat)
    (M : Cubic.Matching.PerfectMatchingEdges (cc5DilutionGraph x y t))
    (c : Fin (cc5DilutionColumnCount x y t))
    (hk : cc5DilutionWord x y t c = .active) (v : Fin 25) :
    Finset (Fin 35) :=
  Finset.univ.filter (fun k =>
    d5lBSel_proved x y t M c hk k = true ∧
      d5lBEmb_proved x y t c hk v ∈ d5lBEdge_proved x y t c hk k)

/-- One incr step equals the row-membership indicator. -/
theorem d5lBIncr_eq_proved (x y t : Nat)
    (M : Cubic.Matching.PerfectMatchingEdges (cc5DilutionGraph x y t))
    (c : Fin (cc5DilutionColumnCount x y t))
    (hk : cc5DilutionWord x y t c = .active) (v : Fin 25) (k : Fin 35) :
    d5lBIncr_proved v (d5lBBits_proved x y t M c hk) k.val =
      (if (d5lBSel_proved x y t M c hk k = true ∧
        d5lBEmb_proved x y t c hk v ∈ d5lBEdge_proved x y t c hk k) then 1 else 0) := by
  have hkLt : k.val < 35 := k.isLt
  have hlen : k.val < certEdgePairs.length := by
    rw [certEdgePairs_length]
    exact hkLt
  obtain ⟨a, b, hget⟩ : ∃ a b : Nat,
      certEdgePairs[k.val]? = some (a, b) := by
    refine ⟨(certEdgePairs[k.val]'hlen).1,
      (certEdgePairs[k.val]'hlen).2, ?_⟩
    have hgg : certEdgePairs[k.val]?
        = some (certEdgePairs[k.val]'hlen) :=
      List.getElem?_eq_getElem hlen
    rw [hgg]
  have hmem := pv_pair_mem_of_get k.val a b hget
  have hab := d5lBCertVals_lt_proved (a, b) hmem
  have htest : ((((d5lBBits_proved x y t M c hk >>> k.val.toUInt64) &&&
      (1 : UInt64)) != 0)) = d5lBSel_proved x y t M c hk k := by
    have h := d5lBRow_ne0_proved x y t M c hk k
    cases ht : (((d5lBBits_proved x y t M c hk >>> k.val.toUInt64) &&&
      (1 : UInt64)) != 0) <;> cases hP : d5lBSel_proved x y t M c hk k <;> simp_all
  have hmemB : ((v.val == a || v.val == b)) =
      decide (d5lBEmb_proved x y t c hk v ∈ d5lBEdge_proved x y t c hk k) := by
    have h1 : ((v.val == a || v.val == b) = true) ↔
        (d5lBEmb_proved x y t c hk v ∈ d5lBEdge_proved x y t c hk k) :=
      d5lBTouchesMem_proved x y t c hk k v a b hab.1 hab.2 hget
    cases hi : (v.val == a || v.val == b) with
    | true =>
      have hm : d5lBEmb_proved x y t c hk v ∈ d5lBEdge_proved x y t c hk k :=
        h1.mp hi
      exact (decide_eq_true hm).symm
    | false =>
      have hm : ¬ d5lBEmb_proved x y t c hk v ∈ d5lBEdge_proved x y t c hk k := by
        intro hmcon
        exact absurd (h1.mpr hmcon) (by rw [hi]; decide)
      exact (decide_eq_false hm).symm
  simp only [d5lBIncr_proved, htest, hget, hmemB]
  by_cases hP : (d5lBSel_proved x y t M c hk k) = true <;>
    by_cases hQ : (decide (d5lBEmb_proved x y t c hk v ∈
      d5lBEdge_proved x y t c hk k)) = true <;>
    simp_all

/-- The incr sum counts the selected incident rows. -/
theorem d5lBSum_eq_card_proved (x y t : Nat)
    (M : Cubic.Matching.PerfectMatchingEdges (cc5DilutionGraph x y t))
    (c : Fin (cc5DilutionColumnCount x y t))
    (hk : cc5DilutionWord x y t c = .active) (v : Fin 25) :
    ∑ i ∈ Finset.range 35, d5lBIncr_proved v (d5lBBits_proved x y t M c hk) i =
      (d5lBSelAt_proved x y t M c hk v).card := by
  have hper : ∀ k : Fin 35, d5lBIncr_proved v (d5lBBits_proved x y t M c hk) k.val =
      (if (d5lBSel_proved x y t M c hk k = true ∧
        d5lBEmb_proved x y t c hk v ∈ d5lBEdge_proved x y t c hk k) then 1 else 0) :=
    fun k => d5lBIncr_eq_proved x y t M c hk v k
  rw [Finset.sum_range]
  trans ∑ k : Fin 35, (if (d5lBSel_proved x y t M c hk k = true ∧
    d5lBEmb_proved x y t c hk v ∈ d5lBEdge_proved x y t c hk k) then 1 else 0)
  · exact Finset.sum_congr rfl (fun k _ => hper k)
  · rw [← Finset.card_filter]
    have himg : (Finset.univ.filter (fun k : Fin 35 =>
        (d5lBSel_proved x y t M c hk k = true ∧
          d5lBEmb_proved x y t c hk v ∈ d5lBEdge_proved x y t c hk k))) =
        d5lBSelAt_proved x y t M c hk v := rfl
    rw [himg]

/-- Selected rows lie in `M`. -/
theorem d5lBSel_sub_proved (x y t : Nat)
    (M : Cubic.Matching.PerfectMatchingEdges (cc5DilutionGraph x y t))
    (c : Fin (cc5DilutionColumnCount x y t))
    (hk : cc5DilutionWord x y t c = .active) (k : Fin 35)
    (h : d5lBSel_proved x y t M c hk k = true) :
    d5lBEdge_proved x y t c hk k ∈ M.val :=
  of_decide_eq_true h

/-- An exposed side-B terminal selects no row. -/
theorem d5lBSelAt_exposed_empty_proved (x y t : Nat)
    [NeZero (cc5DilutionColumnCount x y t)]
    (hx : 0 < x) (ht : 0 < t)
    (M : Cubic.Matching.PerfectMatchingEdges (cc5DilutionGraph x y t))
    (c : Fin (cc5DilutionColumnCount x y t))
    (hk : cc5DilutionWord x y t c = .active) (s : DTerminal)
    (hexp : d5lExtEdge_proved x y t c .B s ∈ M.val) :
    d5lBSelAt_proved x y t M c hk (dTerminalVertex s) = ∅ := by
  rw [Finset.eq_empty_iff_forall_notMem]
  intro k hkMem
  simp only [d5lBSelAt_proved, Finset.mem_filter, Finset.mem_univ,
    true_and] at hkMem
  obtain ⟨hSel, hmem⟩ := hkMem
  have heM := d5lBSel_sub_proved x y t M c hk k hSel
  have heI := d5lBEdge_mem_internal_proved x y t c hk k
  have hv : d5lTermV_proved x y t c .B s ∈ d5lBEdge_proved x y t c hk k := by
    rw [d5lBTermV_eq_proved x y t c hk s]
    exact hmem
  exact d5lTerminal_exposed_no_internal_proved x y t hx ht M c .B s hexp _ heI hv heM

/-- An unexposed side-B terminal selects exactly one row. -/
theorem d5lBSelAt_unexposed_single_proved (x y t : Nat)
    [NeZero (cc5DilutionColumnCount x y t)]
    (hx : 0 < x) (ht : 0 < t)
    (M : Cubic.Matching.PerfectMatchingEdges (cc5DilutionGraph x y t))
    (c : Fin (cc5DilutionColumnCount x y t))
    (hk : cc5DilutionWord x y t c = .active) (s : DTerminal)
    (hunexp : d5lExtEdge_proved x y t c .B s ∉ M.val) :
    (d5lBSelAt_proved x y t M c hk (dTerminalVertex s)).card = 1 := by
  obtain ⟨e, heM, heI, hve⟩ :=
    d5lTerminal_unexposed_has_internal_proved x y t hx ht M c .B s hunexp
  have hveB : d5lBEmb_proved x y t c hk (dTerminalVertex s) ∈ e := by
    rw [← d5lBTermV_eq_proved x y t c hk s]
    exact hve
  obtain ⟨kStar, hkEq, hkMem⟩ :=
    d5lBRow_of_internal_incident_proved x y t c hk _ e heI hveB
  have hSelStar : d5lBSel_proved x y t M c hk kStar = true := by
    simp only [d5lBSel_proved]
    rw [hkEq]
    exact decide_eq_true heM
  have hmemStar : kStar ∈ d5lBSelAt_proved x y t M c hk (dTerminalVertex s) := by
    simp only [d5lBSelAt_proved, Finset.mem_filter, Finset.mem_univ,
      true_and]
    exact ⟨hSelStar, hkMem⟩
  rw [Finset.card_eq_one]
  refine ⟨kStar, ?_⟩
  ext k
  simp only [Finset.mem_singleton]
  constructor
  · intro hkMem2
    simp only [d5lBSelAt_proved, Finset.mem_filter, Finset.mem_univ,
      true_and] at hkMem2
    obtain ⟨hSel2, hmem2⟩ := hkMem2
    have heM2 := d5lBSel_sub_proved x y t M c hk k hSel2
    have hv2 : d5lTermV_proved x y t c .B s ∈ d5lBEdge_proved x y t c hk k := by
      rw [d5lBTermV_eq_proved x y t c hk s]
      exact hmem2
    have hvStar : d5lTermV_proved x y t c .B s ∈ e := hve
    have heq : d5lBEdge_proved x y t c hk k = e := by
      apply d5lTerminal_unique_edge_proved x y t M c .B s _ _ ⟨heM2, hv2⟩
        ⟨heM, hvStar⟩
    have hinj := d5lBEdge_injective_proved x y t c hk (heq.trans hkEq.symm)
    exact hinj
  · intro hkk
    rw [hkk]
    exact hmemStar

/-- A nonterminal side-B vertex selects exactly one row. -/
theorem d5lBSelAt_nonterminal_single_proved (x y t : Nat)
    (hx : 0 < x) (ht : 0 < t)
    (M : Cubic.Matching.PerfectMatchingEdges (cc5DilutionGraph x y t))
    (c : Fin (cc5DilutionColumnCount x y t))
    (hk : cc5DilutionWord x y t c = .active) (v : Fin 25)
    (hv : ∀ s : DTerminal, v ≠ dTerminalVertex s) :
    (d5lBSelAt_proved x y t M c hk v).card = 1 := by
  have hterm : ∀ s : DTerminal,
      cc5DilutionActiveCast hk v ≠ cc5DilutionTerminal (cc5DilutionWord x y t c) s := by
    intro s hs
    have hcast := cc5DilutionActiveCast_terminal (k := cc5DilutionWord x y t c) hk s
    exact hv s (cc5DilutionActiveCast_injective hk (hs.trans hcast.symm))
  have hcard := M.property.2 (d5lBEmb_proved x y t c hk v)
  rw [Finset.card_eq_one] at hcard
  obtain ⟨eStar, heStar⟩ := hcard
  have hmemStar : eStar ∈ M.val.filter
      (fun e => d5lBEmb_proved x y t c hk v ∈ e) := by
    rw [heStar]
    exact Finset.mem_singleton_self eStar
  have heMStar := (Finset.mem_filter.mp hmemStar).1
  have hvStar := (Finset.mem_filter.mp hmemStar).2
  have heIStar : eStar ∈ cc5D5LInternalSide_proved x y t c .B := by
    have hloc : (⟨c, .B, cc5DilutionActiveCast hk v⟩ :
        CC5DilutionVertex x y t) = d5lBEmb_proved x y t c hk v := rfl
    rw [← hloc] at hvStar
    exact d5lInternal_edge_internal_proved x y t hx ht M c .B
      (cc5DilutionActiveCast hk v) hterm eStar heMStar hvStar
  obtain ⟨kStar, hkEq, hkMemStar⟩ :=
    d5lBRow_of_internal_incident_proved x y t c hk v eStar heIStar hvStar
  have hSelStar : d5lBSel_proved x y t M c hk kStar = true := by
    simp only [d5lBSel_proved]
    rw [hkEq]
    exact decide_eq_true heMStar
  have hmemAt : kStar ∈ d5lBSelAt_proved x y t M c hk v := by
    simp only [d5lBSelAt_proved, Finset.mem_filter, Finset.mem_univ,
      true_and]
    exact ⟨hSelStar, hkMemStar⟩
  rw [Finset.card_eq_one]
  refine ⟨kStar, ?_⟩
  ext k
  simp only [Finset.mem_singleton]
  constructor
  · intro hkMem2
    simp only [d5lBSelAt_proved, Finset.mem_filter, Finset.mem_univ,
      true_and] at hkMem2
    obtain ⟨hSel2, hmem2⟩ := hkMem2
    have heM2 := d5lBSel_sub_proved x y t M c hk k hSel2
    have heq : d5lBEdge_proved x y t c hk k = eStar := by
      have hfil : d5lBEdge_proved x y t c hk k ∈ M.val.filter
          (fun e => d5lBEmb_proved x y t c hk v ∈ e) :=
        Finset.mem_filter.mpr ⟨heM2, hmem2⟩
      rw [heStar] at hfil
      exact Finset.mem_singleton.mp hfil
    exact d5lBEdge_injective_proved x y t c hk (heq.trans hkEq.symm)
  · intro hkk
    rw [hkk]
    exact hmemAt

/-! ## Side-B expected degrees and pole validity -/

/-- Terminal-index agreement at terminal vertices (closed check). -/
theorem d5lBTermPos_some_proved :
    ∀ t : DTerminal,
      terminalBitPos (dTerminalVertex t) = some (certTerminalBitIndex t) := by
  decide

/-- Terminal-index agreement outside terminal vertices (closed check). -/
theorem d5lBTermPos_none_proved :
    ∀ v : Fin 25,
      terminalBitPos v = none ↔ ∀ t : DTerminal, v ≠ dTerminalVertex t := by
  decide

/-- Expected degree function, mirroring `isDPoleMatchingValid`'s body. -/
def d5lBExpected_proved (mask : UInt32) (v : Fin 25) : Nat :=
  match terminalBitPos v with
  | some pos =>
    if (mask >>> pos.val.toUInt32) &&& (1 : UInt32) == (1 : UInt32) then
      0
    else 1
  | none => 1

/-- Every side-B pole vertex has its expected internal degree in the
semantic word: 0 at exposed terminals, 1 elsewhere. From exact global
incidence (`d5lTerminal_edge_class_proved`,
`d5lTerminal_exposed_no_internal_proved`,
`d5lTerminal_unexposed_has_internal_proved`,
`d5lInternal_edge_internal_proved`) and the neighbour partition. -/
theorem d5lBDeg_expected_proved (x y t : Nat)
    [NeZero (cc5DilutionColumnCount x y t)]
    (hx : 0 < x) (ht : 0 < t)
    (M : Cubic.Matching.PerfectMatchingEdges (cc5DilutionGraph x y t))
    (c : Fin (cc5DilutionColumnCount x y t))
    (hk : cc5DilutionWord x y t c = .active) (v : Fin 25) :
    vertexDegreeInMatching v (d5lBBits_proved x y t M c hk) =
      d5lBExpected_proved (d5lBMask_proved x y t M c) v := by
  have hdeg : vertexDegreeInMatching v (d5lBBits_proved x y t M c hk) =
      (d5lBSelAt_proved x y t M c hk v).card := by
    rw [d5lBDeg_eq_sum_proved v x y t M c hk, d5lBSum_eq_card_proved x y t M c hk v]
  by_cases hterm : ∃ s : DTerminal, v = dTerminalVertex s
  · obtain ⟨s, rfl⟩ := hterm
    simp only [d5lBExpected_proved, d5lBTermPos_some_proved]
    by_cases hexp : d5lExtEdge_proved x y t c .B s ∈ M.val
    · have hcard : (d5lBSelAt_proved x y t M c hk (dTerminalVertex s)).card = 0 := by
        rw [d5lBSelAt_exposed_empty_proved x y t hx ht M c hk s hexp]
        rfl
      have hbit : (((d5lBMask_proved x y t M c >>>
          (certTerminalBitIndex s).val.toUInt32) &&& (1 : UInt32)) ==
          (1 : UInt32)) = true := by
        have h := d5lBMaskBit_proved x y t M c s
        rw [d5lMaskBit_proved] at h
        rw [h]
        exact decide_eq_true hexp
      rw [hdeg, hcard, ite_eq_left hbit]
    · have hcard : (d5lBSelAt_proved x y t M c hk (dTerminalVertex s)).card = 1 :=
        d5lBSelAt_unexposed_single_proved x y t hx ht M c hk s hexp
      have hbit : ¬ (((d5lBMask_proved x y t M c >>>
          (certTerminalBitIndex s).val.toUInt32) &&& (1 : UInt32)) ==
          (1 : UInt32)) = true := by
        intro hcon
        have h := d5lBMaskBit_proved x y t M c s
        rw [d5lMaskBit_proved] at h
        rw [h] at hcon
        exact hexp (of_decide_eq_true hcon)
      rw [hdeg, hcard, ite_eq_right hbit]
  · have hv : ∀ s : DTerminal, v ≠ dTerminalVertex s := by
      intro s hs
      exact hterm ⟨s, hs⟩
    have hnone : terminalBitPos v = none := (d5lBTermPos_none_proved v).mpr hv
    have hcard : (d5lBSelAt_proved x y t M c hk v).card = 1 :=
      d5lBSelAt_nonterminal_single_proved x y t hx ht M c hk v hv
    simp only [d5lBExpected_proved, hnone]
    rw [hdeg, hcard]

/-- Outer discharge: per-vertex expected degrees close
`isDPoleMatchingValid` by evaluation over closed data
(side-B copy of `pv_valid_outer`). -/
theorem d5lBValid_outer_proved (mask : UInt32) (bits : UInt64)
    (hdeg : ∀ v : Fin 25, vertexDegreeInMatching v bits =
      d5lBExpected_proved mask v) :
    isDPoleMatchingValid bits mask = true := by
  have hdeg' : ∀ v : Fin 25,
      vertexDegreeInMatching v bits = d5lBExpected_proved mask v := hdeg
  have hfin : List.finRange 25 =
      [(0 : Fin 25), 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16,
        17, 18, 19, 20, 21, 22, 23, 24] := rfl
  have e0 : terminalBitPos (0 : Fin 25) = some (certTerminalBitIndex .u) := by
    decide
  have e1 : terminalBitPos (1 : Fin 25) = none := by decide
  have e2 : terminalBitPos (2 : Fin 25) = some (certTerminalBitIndex .v) := by
    decide
  have e3 : terminalBitPos (3 : Fin 25) = none := by decide
  have e4 : terminalBitPos (4 : Fin 25) = none := by decide
  have e5 : terminalBitPos (5 : Fin 25) = none := by decide
  have e6 : terminalBitPos (6 : Fin 25) = none := by decide
  have e7 : terminalBitPos (7 : Fin 25) = none := by decide
  have e8 : terminalBitPos (8 : Fin 25) = none := by decide
  have e9 : terminalBitPos (9 : Fin 25) = none := by decide
  have e10 : terminalBitPos (10 : Fin 25) = none := by decide
  have e11 : terminalBitPos (11 : Fin 25) = none := by decide
  have e12 : terminalBitPos (12 : Fin 25) = some (certTerminalBitIndex .w) := by
    decide
  have e13 : terminalBitPos (13 : Fin 25) = none := by decide
  have e14 : terminalBitPos (14 : Fin 25) = none := by decide
  have e15 : terminalBitPos (15 : Fin 25) = none := by decide
  have e16 : terminalBitPos (16 : Fin 25) = none := by decide
  have e17 : terminalBitPos (17 : Fin 25) = none := by decide
  have e18 : terminalBitPos (18 : Fin 25) = none := by decide
  have e19 : terminalBitPos (19 : Fin 25) = none := by decide
  have e20 : terminalBitPos (20 : Fin 25) = none := by decide
  have e21 : terminalBitPos (21 : Fin 25) = none := by decide
  have e22 : terminalBitPos (22 : Fin 25) = some (certTerminalBitIndex .y) := by
    decide
  have e23 : terminalBitPos (23 : Fin 25) = some (certTerminalBitIndex .x) := by
    decide
  have e24 : terminalBitPos (24 : Fin 25) = none := by decide
  unfold isDPoleMatchingValid
  rw [hfin]
  simp only [hdeg']
  simp only [List.forIn_cons, List.forIn_nil]
  simp only [d5lBExpected_proved, e0, e1, e2, e3, e4, e5, e6, e7, e8, e9, e10,
    e11, e12, e13, e14, e15, e16, e17, e18, e19, e20, e21, e22, e23, e24,
    bne_self_eq_false]
  simp

/-- Main side-B pole restriction validity: the semantic side-B word and
mask of one global perfect matching at one active column satisfy exact
pole incidence. Terminal order is `certTerminalBitIndex`
(`u = 0, v = 1, w = 2, x = 3, y = 4`); internal order is `certEdgePairs`
via `certEdgeFun`. The side-B external identities used are
`d5lExtEdge_rungB_proved` (`B.w` rung), `d5lExtEdge_out3_proved` (`B.u`
lane 3), `d5lExtEdge_out2_proved` (`B.y` lane 2),
`d5lExtEdge_in0_proved` (`B.v` previous lane 0), and
`d5lExtEdge_in1_proved` (`B.x` previous lane 1). -/
theorem d5lBSide_valid_proved (x y t : Nat)
    [NeZero (cc5DilutionColumnCount x y t)]
    (hx : 0 < x) (ht : 0 < t)
    (M : Cubic.Matching.PerfectMatchingEdges (cc5DilutionGraph x y t))
    (c : Fin (cc5DilutionColumnCount x y t))
    (hk : cc5DilutionWord x y t c = .active) :
    isDPoleMatchingValid (d5lBBits_proved x y t M c hk)
      (d5lBMask_proved x y t M c) = true :=
  d5lBValid_outer_proved _ _
    (d5lBDeg_expected_proved x y t hx ht M c hk)



































end SnarkBounds
