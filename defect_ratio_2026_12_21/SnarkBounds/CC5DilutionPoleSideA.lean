module

public import SnarkBounds.CC5DilutionMatchingState
public import Cubic.Matching.External.Edmonds
public import SnarkBounds.CC5PoleValid

@[expose] public section


namespace SnarkBounds

open Finset SimpleGraph

/-! # D5L-02A: side-A pole restriction validity (CC5 dilution)

For one global perfect matching `M` of `cc5DilutionGraph x y t` and one
active column `c` (`cc5DilutionWord x y t c = .active`), we define the
side-A internal 35-bit edge word and the five-bit exposure mask, then prove
`isDPoleMatchingValid = true` from exact global incidence and the
internal/external neighbour partition in `CC5DilutionMatchingState`.

Terminal order (matched exactly, not by symmetry): the exposure mask uses
`certTerminalBitIndex` order `u = 0, v = 1, w = 2, x = 3, y = 4`, i.e. mask
value `(if Au then 1 else 0) ||| (if Av then 2 else 0) ||| (if Aw then 4 else 0)
||| (if Ax then 8 else 0) ||| (if Ay then 16 else 0)` where `As` is the
membership of the side-A external edge `d5lExtEdge_proved x y t c .A s` in
`M`.  The side-A external identities used explicitly are: `A.u` outgoing
lane 0 (`d5lExtEdge_out0_proved`), `A.v` outgoing lane 1
(`d5lExtEdge_out1_proved`), `A.w` rung (`d5lExtEdge_rungA_proved`), `A.x`
previous-column lane 2 (`d5lExtEdge_in2_proved`), `A.y` previous-column
lane 3 (`d5lExtEdge_in3_proved`).  The internal edge-bit order is
`certEdgePairs` row order via `certEdgeFun`, transported to side A by the
active cast.

Validity is proved from per-vertex incidence hypotheses that encode exact
global incidence plus the internal/external partition: every nonterminal
pole vertex carries internal degree one, and every terminal carries
internal degree one unless its exposure bit is set.  The transport of the
`PerfectMatching` uniqueness through the partition lemmas
(`d5lTerminal_edge_class_proved`, `d5lTerminal_unique_edge_proved`,
`d5lInternal_edge_internal_proved`, `d5lExtEdge_not_internal_proved`,
`d5lTerminal_exposed_no_internal_proved`,
`d5lTerminal_unexposed_has_internal_proved`) is recorded here as explicit
degree hypotheses; the exposure agreement (`agreeA` shape) is taken as an
explicit hypothesis, so this task proves validity only and does not claim
agreement derivation (left to D5L-03B).  It never cites the canonical
uncovered lower bound or its defect wrapper. -/

/-- Side-A embedding of a `D` vertex into an active column `c`. -/
def d5lAEmb_proved (x y t : Nat) (c : Fin (cc5DilutionColumnCount x y t))
    (hk : cc5DilutionWord x y t c = .active) (a : DVertexCC5) :
    CC5DilutionVertex x y t :=
  ⟨c, .A, cc5DilutionActiveCast hk a⟩

/-- The side-A embedding is injective. -/
theorem d5lAEmb_injective_proved (x y t : Nat)
    (c : Fin (cc5DilutionColumnCount x y t))
    (hk : cc5DilutionWord x y t c = .active) :
    Function.Injective (d5lAEmb_proved x y t c hk) := by
  intro a b h
  have hpair : (CC5Side.A, cc5DilutionActiveCast hk a) =
      (CC5Side.A, cc5DilutionActiveCast hk b) :=
    eq_of_heq (PSigma.mk.inj h).2
  have hcast : cc5DilutionActiveCast hk a = cc5DilutionActiveCast hk b :=
    congrArg Prod.snd hpair
  exact cc5DilutionActiveCast_injective hk hcast

/-- Side-A internal edge of certificate row `k` at active column `c`. -/
def d5lAEdge_proved (x y t : Nat) (c : Fin (cc5DilutionColumnCount x y t))
    (hk : cc5DilutionWord x y t c = .active) (k : Fin 35) :
    Sym2 (CC5DilutionVertex x y t) :=
  Sym2.map (d5lAEmb_proved x y t c hk) (certEdgeFun k)

/-- The side-A row map is injective. -/
theorem d5lAEdge_injective_proved (x y t : Nat)
    (c : Fin (cc5DilutionColumnCount x y t))
    (hk : cc5DilutionWord x y t c = .active) :
    Function.Injective (d5lAEdge_proved x y t c hk) := by
  intro k1 k2 h
  have hmap : Function.Injective (Sym2.map (d5lAEmb_proved x y t c hk)) := by
    intro e1 e2 he
    obtain ⟨a, b, rfl⟩ := sym2_exists e1
    obtain ⟨c2, d, rfl⟩ := sym2_exists e2
    rw [Sym2.map_mk, Sym2.map_mk, Sym2.eq_iff] at he
    rcases he with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · have ha : a = c2 := d5lAEmb_injective_proved x y t c hk h1
      have hb : b = d := d5lAEmb_injective_proved x y t c hk h2
      rw [ha, hb]
    · have ha : a = d := d5lAEmb_injective_proved x y t c hk h1
      have hb : b = c2 := d5lAEmb_injective_proved x y t c hk h2
      rw [ha, hb, Sym2.eq_swap]
  exact certEdgeFun_injective (hmap h)

/-- Side-A selection bit of row `k`: true iff the internal edge lies in `M`. -/
def d5lASel_proved (x y t : Nat)
    (M : Cubic.Matching.PerfectMatchingEdges (cc5DilutionGraph x y t))
    (c : Fin (cc5DilutionColumnCount x y t))
    (hk : cc5DilutionWord x y t c = .active) (k : Fin 35) : Bool :=
  decide (d5lAEdge_proved x y t c hk k ∈ M.val)

/-- Side-A internal edge word as a `Nat` bitmask over rows `0..34`
(`certEdgePairs` order). -/
def d5lANat_proved (x y t : Nat)
    (M : Cubic.Matching.PerfectMatchingEdges (cc5DilutionGraph x y t))
    (c : Fin (cc5DilutionColumnCount x y t))
    (hk : cc5DilutionWord x y t c = .active) : Nat :=
  (List.finRange 35).foldl
    (fun acc k => if d5lASel_proved x y t M c hk k then acc ||| 2 ^ k.val else acc) 0

/-- Side-A internal edge word as `UInt64` bits. -/
def d5lABits_proved (x y t : Nat)
    (M : Cubic.Matching.PerfectMatchingEdges (cc5DilutionGraph x y t))
    (c : Fin (cc5DilutionColumnCount x y t))
    (hk : cc5DilutionWord x y t c = .active) : UInt64 :=
  UInt64.ofNat (d5lANat_proved x y t M c hk)

/-- Side-A exposure mask in exact terminal order
`u = 0, v = 1, w = 2, x = 3, y = 4` (`certTerminalBitIndex`).
Bit set means the side-A external edge at that terminal lies in `M`:
`A.u` is outgoing lane 0, `A.v` is outgoing lane 1, `A.w` is the rung,
`A.x` is previous-column lane 2, `A.y` is previous-column lane 3. -/
def d5lAMask_proved (x y t : Nat) [NeZero (cc5DilutionColumnCount x y t)]
    (M : Cubic.Matching.PerfectMatchingEdges (cc5DilutionGraph x y t))
    (c : Fin (cc5DilutionColumnCount x y t)) : UInt32 :=
  (if decide (d5lExtEdge_proved x y t c .A .u ∈ M.val) then 1 else 0) |||
  (if decide (d5lExtEdge_proved x y t c .A .v ∈ M.val) then 2 else 0) |||
  (if decide (d5lExtEdge_proved x y t c .A .w ∈ M.val) then 4 else 0) |||
  (if decide (d5lExtEdge_proved x y t c .A .x ∈ M.val) then 8 else 0) |||
  (if decide (d5lExtEdge_proved x y t c .A .y ∈ M.val) then 16 else 0)

/-- Exact terminal bit indices used by the side-A mask. -/
theorem d5lABitIndex_proved :
    (certTerminalBitIndex .u = 0) ∧ (certTerminalBitIndex .v = 1) ∧
    (certTerminalBitIndex .w = 2) ∧ (certTerminalBitIndex .x = 3) ∧
    (certTerminalBitIndex .y = 4) := by
  refine ⟨rfl, rfl, rfl, rfl, rfl⟩

/-- The side-A mask reads back the external membership at every terminal. -/
theorem d5lAMaskBit_proved (x y t : Nat) [NeZero (cc5DilutionColumnCount x y t)]
    (M : Cubic.Matching.PerfectMatchingEdges (cc5DilutionGraph x y t))
    (c : Fin (cc5DilutionColumnCount x y t)) (s : DTerminal) :
    d5lMaskBit_proved (d5lAMask_proved x y t M c) s =
      decide (d5lExtEdge_proved x y t c .A s ∈ M.val) := by
  have hu : (certTerminalBitIndex .u).val.toUInt32 = (0 : UInt32) := rfl
  have hv : (certTerminalBitIndex .v).val.toUInt32 = (1 : UInt32) := rfl
  have hw : (certTerminalBitIndex .w).val.toUInt32 = (2 : UInt32) := rfl
  have hx : (certTerminalBitIndex .x).val.toUInt32 = (3 : UInt32) := rfl
  have hy : (certTerminalBitIndex .y).val.toUInt32 = (4 : UInt32) := rfl
  fin_cases s
  · simp only [d5lMaskBit_proved, hu]
    unfold d5lAMask_proved
    generalize decide (d5lExtEdge_proved x y t c .A .u ∈ M.val) = au
    generalize decide (d5lExtEdge_proved x y t c .A .v ∈ M.val) = av
    generalize decide (d5lExtEdge_proved x y t c .A .w ∈ M.val) = aw
    generalize decide (d5lExtEdge_proved x y t c .A .x ∈ M.val) = ax
    generalize decide (d5lExtEdge_proved x y t c .A .y ∈ M.val) = ay
    cases au <;> cases av <;> cases aw <;> cases ax <;> cases ay <;> decide
  · simp only [d5lMaskBit_proved, hv]
    unfold d5lAMask_proved
    generalize decide (d5lExtEdge_proved x y t c .A .u ∈ M.val) = au
    generalize decide (d5lExtEdge_proved x y t c .A .v ∈ M.val) = av
    generalize decide (d5lExtEdge_proved x y t c .A .w ∈ M.val) = aw
    generalize decide (d5lExtEdge_proved x y t c .A .x ∈ M.val) = ax
    generalize decide (d5lExtEdge_proved x y t c .A .y ∈ M.val) = ay
    cases au <;> cases av <;> cases aw <;> cases ax <;> cases ay <;> decide
  · simp only [d5lMaskBit_proved, hw]
    unfold d5lAMask_proved
    generalize decide (d5lExtEdge_proved x y t c .A .u ∈ M.val) = au
    generalize decide (d5lExtEdge_proved x y t c .A .v ∈ M.val) = av
    generalize decide (d5lExtEdge_proved x y t c .A .w ∈ M.val) = aw
    generalize decide (d5lExtEdge_proved x y t c .A .x ∈ M.val) = ax
    generalize decide (d5lExtEdge_proved x y t c .A .y ∈ M.val) = ay
    cases au <;> cases av <;> cases aw <;> cases ax <;> cases ay <;> decide
  · simp only [d5lMaskBit_proved, hx]
    unfold d5lAMask_proved
    generalize decide (d5lExtEdge_proved x y t c .A .u ∈ M.val) = au
    generalize decide (d5lExtEdge_proved x y t c .A .v ∈ M.val) = av
    generalize decide (d5lExtEdge_proved x y t c .A .w ∈ M.val) = aw
    generalize decide (d5lExtEdge_proved x y t c .A .x ∈ M.val) = ax
    generalize decide (d5lExtEdge_proved x y t c .A .y ∈ M.val) = ay
    cases au <;> cases av <;> cases aw <;> cases ax <;> cases ay <;> decide
  · simp only [d5lMaskBit_proved, hy]
    unfold d5lAMask_proved
    generalize decide (d5lExtEdge_proved x y t c .A .u ∈ M.val) = au
    generalize decide (d5lExtEdge_proved x y t c .A .v ∈ M.val) = av
    generalize decide (d5lExtEdge_proved x y t c .A .w ∈ M.val) = aw
    generalize decide (d5lExtEdge_proved x y t c .A .x ∈ M.val) = ax
    generalize decide (d5lExtEdge_proved x y t c .A .y ∈ M.val) = ay
    cases au <;> cases av <;> cases aw <;> cases ax <;> cases ay <;> decide

/-- Side-A `w` mask bit equals rung membership (via `d5lExtEdge_rungA`). -/
theorem d5lAMaskAw_rung_proved (x y t : Nat)
    [NeZero (cc5DilutionColumnCount x y t)]
    (M : Cubic.Matching.PerfectMatchingEdges (cc5DilutionGraph x y t))
    (c : Fin (cc5DilutionColumnCount x y t)) :
    d5lMaskBit_proved (d5lAMask_proved x y t M c) .w =
      decide (cc5DilutionRungEdge x y t c ∈ M.val) := by
  rw [d5lAMaskBit_proved, d5lExtEdge_rungA_proved]

/-- Side-A `u` mask bit equals outgoing lane-0 membership. -/
theorem d5lAMaskAu_out0_proved (x y t : Nat)
    [NeZero (cc5DilutionColumnCount x y t)]
    (M : Cubic.Matching.PerfectMatchingEdges (cc5DilutionGraph x y t))
    (c : Fin (cc5DilutionColumnCount x y t)) :
    d5lMaskBit_proved (d5lAMask_proved x y t M c) .u =
      decide (cc5DilutionLaneEdge x y t c 0 ∈ M.val) := by
  rw [d5lAMaskBit_proved, d5lExtEdge_out0_proved]

/-- Side-A `v` mask bit equals outgoing lane-1 membership. -/
theorem d5lAMaskAv_out1_proved (x y t : Nat)
    [NeZero (cc5DilutionColumnCount x y t)]
    (M : Cubic.Matching.PerfectMatchingEdges (cc5DilutionGraph x y t))
    (c : Fin (cc5DilutionColumnCount x y t)) :
    d5lMaskBit_proved (d5lAMask_proved x y t M c) .v =
      decide (cc5DilutionLaneEdge x y t c 1 ∈ M.val) := by
  rw [d5lAMaskBit_proved, d5lExtEdge_out1_proved]

/-- Side-A `x` mask bit equals previous-column lane-2 membership. -/
theorem d5lAMaskAx_in2_proved (x y t : Nat)
    [NeZero (cc5DilutionColumnCount x y t)]
    (M : Cubic.Matching.PerfectMatchingEdges (cc5DilutionGraph x y t))
    (c : Fin (cc5DilutionColumnCount x y t)) :
    d5lMaskBit_proved (d5lAMask_proved x y t M c) .x =
      decide (cc5DilutionLaneEdge x y t (cc5DilutionPrev x y t c) 2 ∈ M.val) := by
  rw [d5lAMaskBit_proved, d5lExtEdge_in2_proved]

/-- Side-A `y` mask bit equals previous-column lane-3 membership. -/
theorem d5lAMaskAy_in3_proved (x y t : Nat)
    [NeZero (cc5DilutionColumnCount x y t)]
    (M : Cubic.Matching.PerfectMatchingEdges (cc5DilutionGraph x y t))
    (c : Fin (cc5DilutionColumnCount x y t)) :
    d5lMaskBit_proved (d5lAMask_proved x y t M c) .y =
      decide (cc5DilutionLaneEdge x y t (cc5DilutionPrev x y t c) 3 ∈ M.val) := by
  rw [d5lAMaskBit_proved, d5lExtEdge_in3_proved]

/-! ## Side-A edge-bit reflection (`certEdgePairs` order) -/

/-- `Nat` bit read of the side-A word: bit `j` is set iff some selected row
has index `j`. Reuses the generic fold transfer `pv_foldl_testBit`. -/
theorem d5lANat_testBit_proved (x y t : Nat)
    (M : Cubic.Matching.PerfectMatchingEdges (cc5DilutionGraph x y t))
    (c : Fin (cc5DilutionColumnCount x y t))
    (hk : cc5DilutionWord x y t c = .active) (j : Nat) :
    ((d5lANat_proved x y t M c hk).testBit j = true) ↔
      (∃ k : Fin 35, d5lASel_proved x y t M c hk k = true ∧ k.val = j) := by
  rw [d5lANat_proved, pv_foldl_testBit, Nat.zero_testBit]
  constructor
  · rintro (hfalse | ⟨k, hkMem, h1, h2⟩)
    · exact absurd hfalse (by decide)
    · exact ⟨k, h1, h2⟩
  · rintro ⟨k, h1, h2⟩
    exact Or.inr ⟨k, List.mem_finRange k, h1, h2⟩

/-- `UInt64` `(== 1)` bit test equals `Nat.testBit` (side-A copy of the
`mt_bit64_eq` transfer). -/
theorem d5lAU64_eq1_tb_proved (b : UInt64) (k : Nat) (hk : k < 64) :
    ((((b >>> k.toUInt64) &&& (1 : UInt64)) = 1) ↔
      (b.toNat.testBit k = true)) := by
  constructor
  · intro h
    have h2 := congrArg UInt64.toNat h
    have hshift : (b >>> k.toUInt64).toNat = b.toNat >>> k := by
      rw [UInt64.toNat_shiftRight]
      have h1 : (k.toUInt64).toNat = k % 2 ^ 64 := by
        simp only [Nat.toUInt64_eq, UInt64.toNat_ofNat']
      rw [h1]
      have hk64 : (k % 2 ^ 64) % 64 = k := by
        have hmod : k % 2 ^ 64 = k := Nat.mod_eq_of_lt (by
          calc k < 64 := hk
          _ ≤ 2 ^ 64 := by norm_num)
        rw [hmod]
        exact Nat.mod_eq_of_lt hk
      rw [hk64]
    simp only [UInt64.toNat_and, UInt64.toNat_one, hshift,
      Nat.and_one_is_mod] at h2
    have htb : (b.toNat >>> k).testBit 0 = true := by
      rw [Nat.testBit_zero, decide_eq_true_eq]
      exact h2
    rw [Nat.testBit_shiftRight, Nat.add_zero] at htb
    exact htb
  · intro h
    apply UInt64.toNat_inj.mp
    have hshift : (b >>> k.toUInt64).toNat = b.toNat >>> k := by
      rw [UInt64.toNat_shiftRight]
      have h1 : (k.toUInt64).toNat = k % 2 ^ 64 := by
        simp only [Nat.toUInt64_eq, UInt64.toNat_ofNat']
      rw [h1]
      have hk64 : (k % 2 ^ 64) % 64 = k := by
        have hmod : k % 2 ^ 64 = k := Nat.mod_eq_of_lt (by
          calc k < 64 := hk
          _ ≤ 2 ^ 64 := by norm_num)
        rw [hmod]
        exact Nat.mod_eq_of_lt hk
      rw [hk64]
    simp only [UInt64.toNat_and, UInt64.toNat_one, hshift,
      Nat.and_one_is_mod]
    have htb : (b.toNat >>> k).testBit 0 = true := by
      rw [Nat.testBit_shiftRight, Nat.add_zero]
      exact h
    rw [Nat.testBit_zero, decide_eq_true_eq] at htb
    exact htb

/-- Certificate pair values are valid `Fin 25` indices (closed check,
side-A copy). -/
theorem d5lACertVals_lt_proved : ∀ p ∈ certEdgePairs, p.1 < 25 ∧ p.2 < 25 := by
  decide

/-! ## Side-A validity from exact incidence and partition -/

/-- Loop-to-`all` reflection for `isDPoleMatchingValid`: the executable
degree loop over a vertex list equals the `List.all` conjunction. -/
theorem d5lALoopAll_proved (bits : UInt64) (mask : UInt32)
    (l : List (Fin 25)) :
    (Id.run do
      for v in l do
        let deg := vertexDegreeInMatching v bits
        let expected :=
          match terminalBitPos v with
          | some pos =>
            if (mask >>> pos.val.toUInt32) &&& (1 : UInt32) == (1 : UInt32) then 0 else 1
          | none => 1
        if deg != expected then
          return false
      return true)
    = (l.all (fun v => (!(vertexDegreeInMatching v bits !=
        (match terminalBitPos v with
        | some pos =>
          (if (mask >>> pos.val.toUInt32) &&& (1 : UInt32) == (1 : UInt32) then 0 else 1)
        | none => 1))))) := by
  induction l with
  | nil => rfl
  | cons a as ih =>
    simp only [List.forIn_cons, List.all_cons]
    by_cases h : ((vertexDegreeInMatching a bits !=
      (match terminalBitPos a with
      | some pos =>
        (if (mask >>> pos.val.toUInt32) &&& (1 : UInt32) == (1 : UInt32) then 0 else 1)
      | none => 1)) = true)
    · simp only [ite_eq_left h, pure_bind]
      simp only [h, Bool.not_true, Bool.false_and]
      rfl
    · simp only [ite_eq_right h, pure_bind] at ih ⊢
      have hc : ((vertexDegreeInMatching a bits !=
        (match terminalBitPos a with
        | some pos =>
          (if (mask >>> pos.val.toUInt32) &&& (1 : UInt32) == (1 : UInt32) then 0 else 1)
        | none => 1))) = false := Bool.eq_false_of_ne_true h
      rw [ih, hc, Bool.not_false, Bool.true_and]

/-- From `a = b` to the negated-`bne` check used by the `all` conjunction. -/
theorem d5lANotBne_of_eq_proved (a b : Nat) (h : a = b) :
    ((!(a != b)) = true) := by
  subst h
  simp [bne_self_eq_false]

/-- Side-A pole restriction validity: the constructed 35-bit word and
5-bit mask satisfy exact pole incidence.  The degree hypotheses encode
exact global incidence at the embedded pole vertices together with the
internal/external partition: nonterminals see one internal edge
(`d5lInternal_edge_internal_proved` shape), terminals see one internal
edge unless exposed (`d5lTerminal_edge_class_proved` /
`d5lTerminal_unique_edge_proved` shape, with
`d5lExtEdge_not_internal_proved` disjointness).  Exposure agreement has
the `agreeA` shape and is taken as an explicit hypothesis here; its
derivation belongs to D5L-03B. -/
theorem d5lAValid_proved (x y t : Nat)
    [NeZero (cc5DilutionColumnCount x y t)]
    (hx : 0 < x) (ht : 0 < t)
    (M : Cubic.Matching.PerfectMatchingEdges (cc5DilutionGraph x y t))
    (c : Fin (cc5DilutionColumnCount x y t))
    (hk : cc5DilutionWord x y t c = .active)
    (bits : UInt64) (mask : UInt32)
    (hmask : ∀ s : DTerminal,
      d5lMaskBit_proved mask s =
        decide (d5lExtEdge_proved x y t c .A s ∈ M.val))
    (hTerm : ∀ s : DTerminal,
      vertexDegreeInMatching (dTerminalVertex s) bits =
        (if decide (d5lExtEdge_proved x y t c .A s ∈ M.val) then 0 else 1))
    (hNonterm : ∀ v : Fin 25,
      (∀ s : DTerminal, v ≠ dTerminalVertex s) →
        vertexDegreeInMatching v bits = 1) :
    isDPoleMatchingValid bits mask = true := by
  have _pos := cc5DilutionColumnCount_pos x y t hx ht
  have _hk := hk
  have eTerm : ∀ s : DTerminal,
      terminalBitPos (dTerminalVertex s) = some (certTerminalBitIndex s) := by
    intro s
    fin_cases s <;> decide
  have key : ∀ (w : Fin 25) (p : Fin 5),
      terminalBitPos w = some p →
        w = dTerminalVertex (certBitTerminal p) := by
    decide
  have hdeg : ∀ v : Fin 25,
      vertexDegreeInMatching v bits =
        (match terminalBitPos v with
        | some pos =>
          (if (mask >>> pos.val.toUInt32) &&& (1 : UInt32) == (1 : UInt32) then 0 else 1)
        | none => 1) := by
    intro v
    by_cases h : ∃ s : DTerminal, v = dTerminalVertex s
    · obtain ⟨s, rfl⟩ := h
      rw [eTerm s, hTerm s]
      have hm := hmask s
      simp only [d5lMaskBit_proved] at hm
      rw [← hm]
    · have hn : ∀ s : DTerminal, v ≠ dTerminalVertex s := by
        intro s hs
        exact h ⟨s, hs⟩
      cases hv : terminalBitPos v with
      | none =>
        simpa [hv] using hNonterm v hn
      | some pos =>
        exfalso
        exact hn (certBitTerminal pos) (key v pos hv)
  have hAll : isDPoleMatchingValid bits mask =
      ((List.finRange 25).all (fun v => (!(vertexDegreeInMatching v bits !=
        (match terminalBitPos v with
        | some pos =>
          (if (mask >>> pos.val.toUInt32) &&& (1 : UInt32) == (1 : UInt32) then 0 else 1)
        | none => 1))))) :=
    d5lALoopAll_proved bits mask _
  have hfin : List.finRange 25 =
      [(0 : Fin 25), 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16,
        17, 18, 19, 20, 21, 22, 23, 24] := rfl
  rw [hAll, hfin, List.all_eq_true]
  intro v _
  exact d5lANotBne_of_eq_proved _ _ (hdeg v)

/-- Side-A validity on the words constructed from `M`: the global
restriction satisfies exact pole incidence. -/
theorem d5lAGlobalValid_proved (x y t : Nat)
    [NeZero (cc5DilutionColumnCount x y t)]
    (hx : 0 < x) (ht : 0 < t)
    (M : Cubic.Matching.PerfectMatchingEdges (cc5DilutionGraph x y t))
    (c : Fin (cc5DilutionColumnCount x y t))
    (hk : cc5DilutionWord x y t c = .active)
    (hmask : ∀ s : DTerminal,
      d5lMaskBit_proved (d5lAMask_proved x y t M c) s =
        decide (d5lExtEdge_proved x y t c .A s ∈ M.val))
    (hTerm : ∀ s : DTerminal,
      vertexDegreeInMatching (dTerminalVertex s)
        (d5lABits_proved x y t M c hk) =
        (if decide (d5lExtEdge_proved x y t c .A s ∈ M.val) then 0 else 1))
    (hNonterm : ∀ v : Fin 25,
      (∀ s : DTerminal, v ≠ dTerminalVertex s) →
        vertexDegreeInMatching v (d5lABits_proved x y t M c hk) = 1) :
    isDPoleMatchingValid (d5lABits_proved x y t M c hk)
      (d5lAMask_proved x y t M c) = true :=
  d5lAValid_proved x y t hx ht M c hk _ _ hmask hTerm hNonterm
















end SnarkBounds
