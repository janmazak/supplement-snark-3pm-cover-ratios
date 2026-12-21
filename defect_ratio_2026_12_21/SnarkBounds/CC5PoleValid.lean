module

public import SnarkBounds.CC5TransferTables
public import Cubic.Matching.External.Edmonds

@[expose] public section


namespace SnarkBounds

open Finset SimpleGraph

set_option linter.unusedVariables false in




/-!
# Pole restriction validity

The restriction of a global perfect matching `M` of `cc5Lift n` to one
pole side `(c, side)` is a
valid D-pole matching for the exposed mask (`attempt_pole_valid_gap`).
This is independent of the completeness enumeration (gap R2), chaining
(gap R3), and cost (gap R4); none of those are touched here.

Proof outline, per pole side `(c, side)` with global perfect matching `M`:
- mask half (`attempt_mask_exists`): fold the five exposed Props into bits
  0..4 of a `UInt32`; pure finite-data construction.
- encoding (`pvBits`): fold the 35 certificate rows, setting bit `k` iff
  the internal lift edge `pvEdge k` lies in `M`.
- program transfer (`pv_row_test`, `pv_loop_eq`, `pv_deg_eq_sum`): the
  checker's bit tests read exactly the selection predicate, and its
  range loop counts selected incident rows. The range loop is discharged
  by descending induction via `Std.Range.forIn'.loop.eq_def`; the outer
  25-vertex loop by simp-unrolling over a closed `finRange` literal.
- restriction theory (`pvSelAt`, `pv_SelAt_card`): the selected incident
  edges are counted by a Finset card, which is 1 iff the unique `M`-edge
  at the pole vertex is internal and 0 otherwise (perfect-matching
  uniqueness; no external classification needed at terminals).
- expected degrees (`pv_deg_expected`): terminals use exposed/unexposed
  status with the mask-bits agreement; nonterminals use the tracked
  `cc5Lift_neighborFinset_nonterminal` classification
  (`pv_nonterminal_internal`).
- outer discharge (`pv_valid_outer`): the per-vertex equations close
  `isDPoleMatchingValid` by evaluation over closed data.

The proof uses the certificate transfer
`certEdgeSym2_toFinset` / `certEdgeFun_image_eq` /
`certEdgeFun_injective` / `certEdgeFun_mem` and the
`cc5Lift_neighborFinset_nonterminal` incidence classification with
`dGraph_adj_iff`. The terminal-index agreement
(`pv_terminalBitPos_some` / `pv_terminalBitPos_none`) is proved here by
`decide` on closed data. The rung/seam endpoint
facts (`attempt_rung_not_internal`, `attempt_seam*_not_internal`) concern
cross-pole edges used by chaining and connector accounting; the per-pole
validity argument does not need them.
-/

/-- Pole vertex `(c, side, dTerminalVertex t)` in the lift. -/
def attemptPoleVertex (n : Nat) (c : Fin (4 * n)) (side : CC5Side)
    (t : DTerminal) : CC5Vertex n :=
  ⟨c, side, dTerminalVertex t⟩

/-- Exposed Prop: the unique `M`-edge at the pole vertex is not a
D-internal edge of this pole. -/
def attemptExposed (n : Nat) (M : Cubic.Matching.PerfectMatchingEdges (cc5Lift n))
    (c : Fin (4 * n)) (side : CC5Side) (t : DTerminal) : Prop :=
  ∃ e ∈ M.val, attemptPoleVertex n c side t ∈ e ∧
    e ∉ cc5ColInternalEdges n c side

/-- A `UInt32` mask matches the exposed pattern of `M` at `(c, side)`. -/
def attemptMaskMatches (n : Nat) (M : Cubic.Matching.PerfectMatchingEdges (cc5Lift n))
    (c : Fin (4 * n)) (side : CC5Side) (mask : UInt32) : Prop :=
  ∀ t : DTerminal,
    ((mask >>> (certTerminalBitIndex t).val.toUInt32) &&& (1 : UInt32) =
      (1 : UInt32)) ↔
    attemptExposed n M c side t

def attemptExposedDecidable (n : Nat) (M : Cubic.Matching.PerfectMatchingEdges (cc5Lift n))
    (c : Fin (4 * n)) (side : CC5Side) (t : DTerminal) :
    Decidable (attemptExposed n M c side t) := by
  unfold attemptExposed
  infer_instance

lemma attempt_mask_exists (n : Nat) (M : Cubic.Matching.PerfectMatchingEdges (cc5Lift n))
    (c : Fin (4 * n)) (side : CC5Side) :
    ∃ mask : UInt32, attemptMaskMatches n M c side mask := by
  have hu := attemptExposedDecidable n M c side .u
  have hv := attemptExposedDecidable n M c side .v
  have hw := attemptExposedDecidable n M c side .w
  have hx := attemptExposedDecidable n M c side .x
  have hy := attemptExposedDecidable n M c side .y
  refine ⟨(if attemptExposed n M c side .u then 1 else 0) |||
    (if attemptExposed n M c side .v then 2 else 0) |||
    (if attemptExposed n M c side .w then 4 else 0) |||
    (if attemptExposed n M c side .x then 8 else 0) |||
    (if attemptExposed n M c side .y then 16 else 0), ?_⟩
  intro t
  by_cases hu : attemptExposed n M c side .u <;>
    by_cases hv : attemptExposed n M c side .v <;>
    by_cases hw : attemptExposed n M c side .w <;>
    by_cases hx : attemptExposed n M c side .x <;>
    by_cases hy : attemptExposed n M c side .y <;>
    fin_cases t <;> simp_all <;> decide





/-- Pole embedding of a D-vertex into column `c`, side `side`
(reducible so tracked triple-lemmas apply syntactically). -/
abbrev pvEmb (n : Nat) (c : Fin (4 * n)) (side : CC5Side) (u : DVertexCC5) :
    CC5Vertex n :=
  ⟨c, side, u⟩

/-- Internal lift edge of row `k` at `(c, side)`. -/
def pvEdge (n : Nat) (c : Fin (4 * n)) (side : CC5Side) (k : Fin 35) :
    Sym2 (CC5Vertex n) :=
  Sym2.map (pvEmb n c side) (certEdgeFun k)

/-- Selection predicate: row `k` is taken iff its internal edge lies in `M`. -/
def pvSel (n : Nat) (M : Cubic.Matching.PerfectMatchingEdges (cc5Lift n))
    (c : Fin (4 * n)) (side : CC5Side) (k : Fin 35) : Bool :=
  decide (pvEdge n c side k ∈ M.val)

/-- Encoded edge set as a `Nat` bitmask over rows `0..34`. -/
def pvNat (n : Nat) (M : Cubic.Matching.PerfectMatchingEdges (cc5Lift n))
    (c : Fin (4 * n)) (side : CC5Side) : Nat :=
  (List.finRange 35).foldl
    (fun acc k => if pvSel n M c side k then acc ||| 2 ^ k.val else acc) 0

/-- Encoded edge set as `UInt64` bits. -/
def pvBits (n : Nat) (M : Cubic.Matching.PerfectMatchingEdges (cc5Lift n))
    (c : Fin (4 * n)) (side : CC5Side) : UInt64 :=
  UInt64.ofNat (pvNat n M c side)

theorem pv_foldl_testBit (P : Fin 35 → Bool) (l : List (Fin 35))
    (acc j : Nat) :
    (((l.foldl (fun a k => if P k then a ||| 2 ^ k.val else a) acc).testBit j) =
      true) ↔
    ((acc.testBit j = true) ∨ (∃ k ∈ l, P k = true ∧ k.val = j)) := by
  induction l generalizing acc with
  | nil => simp
  | cons hd tl ih =>
    rw [List.foldl_cons, ih]
    by_cases hP : P hd = true
    · rw [ite_eq_left hP, Nat.testBit_or, Nat.testBit_two_pow, Bool.or_eq_true,
        decide_eq_true_eq]
      simp only [List.mem_cons]
      constructor
      · rintro ((h | h) | ⟨k, hk, h1, h2⟩)
        · exact Or.inl h
        · exact Or.inr ⟨hd, Or.inl rfl, hP, h⟩
        · exact Or.inr ⟨k, Or.inr hk, h1, h2⟩
      · rintro (h | ⟨k, rfl | hk, h1, h2⟩)
        · exact Or.inl (Or.inl h)
        · exact Or.inl (Or.inr h2)
        · exact Or.inr ⟨k, hk, h1, h2⟩
    · rw [ite_eq_right hP]
      simp only [List.mem_cons]
      constructor
      · rintro (h | ⟨k, hk, h1, h2⟩)
        · exact Or.inl h
        · exact Or.inr ⟨k, Or.inr hk, h1, h2⟩
      · rintro (h | ⟨k, rfl | hk, h1, h2⟩)
        · exact Or.inl h
        · exact absurd h1 hP
        · exact Or.inr ⟨k, hk, h1, h2⟩

theorem pv_testBit_iff (n : Nat) (M : Cubic.Matching.PerfectMatchingEdges (cc5Lift n))
    (c : Fin (4 * n)) (side : CC5Side) (j : Nat) :
    ((pvNat n M c side).testBit j = true) ↔
      (∃ k : Fin 35, pvSel n M c side k = true ∧ k.val = j) := by
  rw [pvNat, pv_foldl_testBit, Nat.zero_testBit]
  constructor
  · rintro (hfalse | ⟨k, hk, h1, h2⟩)
    · exact absurd hfalse (by decide)
    · exact ⟨k, h1, h2⟩
  · rintro ⟨k, h1, h2⟩
    exact Or.inr ⟨k, List.mem_finRange k, h1, h2⟩

theorem pv_toUInt64_toNat (k : Nat) :
    (Nat.toUInt64 k).toNat = k % 2 ^ 64 :=
  UInt64.toNat_ofNat

theorem pv_ofNat_toNat (m : Nat) :
    (UInt64.ofNat m).toNat = m % 2 ^ 64 :=
  UInt64.toNat_ofNat

theorem pv_ne_zero_iff (x : UInt64) : (x ≠ 0) ↔ (x.toNat ≠ 0) := by
  constructor
  · intro h ht
    have hx : x = UInt64.ofNat x.toNat := UInt64.ofNat_toNat.symm
    rw [ht] at hx
    exact h hx
  · intro h he
    have h0 : (0 : UInt64).toNat = 0 := by decide
    rw [he] at h
    exact h h0

theorem pv_uint64_test_iff (bits : UInt64) (k : Nat) (hk : k < 64) :
    ((((bits >>> (Nat.toUInt64 k)) &&& (1 : UInt64))) != 0) = true ↔
      (bits.toNat.testBit k = true) := by
  rw [bne_iff_ne, pv_ne_zero_iff, UInt64.toNat_and, UInt64.toNat_shiftRight,
    pv_toUInt64_toNat]
  have hk64 : (k % 2 ^ 64) % 64 = k := by
    have h1 : k % 2 ^ 64 = k := Nat.mod_eq_of_lt (by
      calc k < 64 := hk
      _ ≤ 2 ^ 64 := by norm_num)
    rw [h1]
    exact Nat.mod_eq_of_lt hk
  rw [hk64, show (1 : UInt64).toNat = 1 from by decide,
    Nat.and_one_is_mod]
  have h0 : (((bits.toNat >>> k) % 2) ≠ 0) ↔ (((bits.toNat >>> k) % 2) = 1) := by
    omega
  rw [h0]
  have h1 : (((bits.toNat >>> k).testBit 0) = true) ↔
      (((bits.toNat >>> k) % 2) = 1) := by
    rw [Nat.testBit_zero, decide_eq_true_eq]
  rw [← h1, Nat.testBit_shiftRight, Nat.add_zero]

theorem pv_row_test (n : Nat) (M : Cubic.Matching.PerfectMatchingEdges (cc5Lift n))
    (c : Fin (4 * n)) (side : CC5Side) (k : Nat) (hk : k < 35) :
    ((((pvBits n M c side >>> (Nat.toUInt64 k)) &&& (1 : UInt64))) != 0) =
      true ↔
      (pvSel n M c side ⟨k, hk⟩ = true) := by
  have hk64 : k < 64 := by omega
  rw [pv_uint64_test_iff _ k hk64, pvBits, pv_ofNat_toNat,
    Nat.testBit_mod_two_pow, decide_eq_true hk64, Bool.true_and,
    pv_testBit_iff]
  constructor
  · rintro ⟨k', h1, h2⟩
    have heq : k' = ⟨k, hk⟩ := Fin.ext h2
    rw [heq] at h1
    exact h1
  · intro h
    exact ⟨⟨k, hk⟩, h, rfl⟩





/-- One-row increment of the degree loop. Mirrors the body of
`vertexDegreeInMatching`: 1 iff row `a` is selected and incident to `v`. -/
def pvIncr (v : Fin 25) (bits : UInt64) (a : Nat) : Nat :=
  if (((bits >>> a.toUInt64) &&& (1 : UInt64)) != 0) = true then
    match certEdgePairs[a]? with
    | some (p1, p2) => if (v.val == p1 || v.val == p2) = true then 1 else 0
    | none => 0
  else 0

theorem pv_loop_eq (v : Fin 25) (bits : UInt64) (d s : Nat) (hsd : s + d = 35)
    (b : Nat) (h1 : (s - 0) % 1 = 0) (h2 : 0 ≤ s) :
    Std.Legacy.Range.forIn' (m := Id)
      { start := s, stop := 35, step_pos := Nat.zero_lt_one }
      b
      (fun a _x r =>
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
      =
      b + ∑ i ∈ Finset.Ico s 35, pvIncr v bits i := by
  change @ForIn'.forIn' Id Std.Legacy.Range Nat inferInstance inferInstance Nat
    { start := s, stop := 35, step_pos := Nat.zero_lt_one } b _ = _
  rw [Std.Legacy.Range.forIn'_eq_forIn'_range'
    ({ start := s, stop := 35, step_pos := Nat.zero_lt_one } : Std.Legacy.Range) b _]
  simp only [Std.Legacy.Range.size]
  have hsize : (35 - s + 1 - 1) / 1 = d := by omega
  rw [hsize]
  induction d generalizing s b with
  | zero =>
    simp only [List.range'_zero, List.forIn'_nil]
    have hs35 : s = 35 := by omega
    subst hs35
    change b = b
    rfl
  | succ d ih =>
    have hlt : s < 35 := by omega
    simp only [List.range'_succ, List.forIn'_cons]
    have hsplit : ∑ i ∈ Finset.Ico s 35, pvIncr v bits i
        = pvIncr v bits s + ∑ i ∈ Finset.Ico (s + 1) 35, pvIncr v bits i := by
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
        have hincr : pvIncr v bits s = 0 := by
          simp only [pvIncr, ite_eq_left ht, hget]
        have ih' := ih (s + 1) (by omega) b (by omega) (by omega) (by omega)
        rw [hsplit, hincr, ih']
        ac_rfl
      | some p =>
        obtain ⟨p1, p2⟩ := p
        dsimp only
        by_cases hi : ((v.val == p1 || v.val == p2) = true)
        · rw [ite_eq_left hi]
          simp only [pure_bind]
          have hincr : pvIncr v bits s = 1 := by
            simp only [pvIncr, ite_eq_left ht, hget, ite_eq_left hi]
          have ih' := ih (s + 1) (by omega) (b + 1) (by omega) (by omega) (by omega)
          rw [hsplit, hincr, ih']
          ac_rfl
        · rw [ite_eq_right hi]
          simp only [pure_bind]
          have hincr : pvIncr v bits s = 0 := by
            simp only [pvIncr, ite_eq_left ht, hget, ite_eq_right hi]
          have ih' := ih (s + 1) (by omega) b (by omega) (by omega) (by omega)
          rw [hsplit, hincr, ih']
          ac_rfl
    · rw [ite_eq_right ht]
      simp only [pure_bind]
      have hincr : pvIncr v bits s = 0 := by
        simp only [pvIncr, ite_eq_right ht]
      have ih' := ih (s + 1) (by omega) b (by omega) (by omega) (by omega)
      rw [hsplit, hincr, ih']
      ac_rfl



theorem pv_deg_eq_sum (v : Fin 25) (n : Nat) (M : Cubic.Matching.PerfectMatchingEdges (cc5Lift n))
    (c : Fin (4 * n)) (side : CC5Side) :
    vertexDegreeInMatching v (pvBits n M c side) =
      ∑ i ∈ Finset.range 35, pvIncr v (pvBits n M c side) i := by
  have h := pv_loop_eq v (pvBits n M c side) 35 0 (by omega) 0
    (Nat.mod_one _) (Nat.zero_le _)
  rw [Nat.Ico_zero_eq_range, Nat.zero_add] at h
  simp only [vertexDegreeInMatching, bind_pure]
  exact h

/-! Selection-set transfer: the loop sum counts selected internal edges. -/

/-- Certificate pair values are valid `Fin 25` indices (closed check). -/
theorem pv_certVals_lt : ∀ p ∈ certEdgePairs, p.1 < 25 ∧ p.2 < 25 := by
  decide

theorem pv_pair_mem_of_get (k : Nat) (a b : Nat)
    (hget : certEdgePairs[k]? = some (a, b)) : (a, b) ∈ certEdgePairs := by
  obtain ⟨hlen, hval⟩ := List.getElem?_eq_some_iff.mp hget
  exact hval ▸ List.getElem_mem hlen

theorem pv_cast_val (a : Nat) (ha : a < 25) :
    (Fin.ofNat 25 a).val = a := by
  have hcast : (Fin.ofNat 25 a).val = a % 25 := rfl
  rw [hcast]
  exact Nat.mod_eq_of_lt ha

theorem pv_certEdgeFun_eq (k : Nat) (hk : k < 35) (a b : Nat)
    (hget : certEdgePairs[k]? = some (a, b)) :
    certEdgeFun ⟨k, hk⟩ =
      s(Fin.ofNat 25 a, Fin.ofNat 25 b) := by
  have hmap : (certEdgePairs.map
      (fun p => s(Fin.ofNat 25 p.1, Fin.ofNat 25 p.2)))[k]? =
      some s(Fin.ofNat 25 a, Fin.ofNat 25 b) := by
    rw [List.getElem?_map, hget]
    rfl
  have hmap2 : certEdgeSym2[k]? =
      some s(Fin.ofNat 25 a, Fin.ofNat 25 b) := hmap
  obtain ⟨hh, hval⟩ := List.getElem?_eq_some_iff.mp hmap2
  have hfun : certEdgeFun ⟨k, hk⟩ =
      certEdgeSym2.get ⟨k, by rw [certEdgeSym2_length]; exact hk⟩ := rfl
  rw [hfun, List.get_eq_getElem]
  exact hval

theorem pvEmb_injective (n : Nat) (c : Fin (4 * n)) (side : CC5Side) :
    Function.Injective (pvEmb n c side) := by
  intro u v h
  exact cc5Vertex_eq_of_eq h

theorem pvSym2Map_injective (n : Nat) (c : Fin (4 * n)) (side : CC5Side) :
    Function.Injective (Sym2.map (pvEmb n c side)) := by
  intro e1 e2 h
  obtain ⟨a, b, rfl⟩ := sym2_exists e1
  obtain ⟨c2, d, rfl⟩ := sym2_exists e2
  rw [Sym2.map_mk, Sym2.map_mk, Sym2.eq_iff] at h
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · have ha : a = c2 := pvEmb_injective n c side h1
    have hb : b = d := pvEmb_injective n c side h2
    rw [ha, hb]
  · have ha : a = d := pvEmb_injective n c side h1
    have hb : b = c2 := pvEmb_injective n c side h2
    rw [ha, hb, Sym2.eq_swap]

theorem pvEdge_injective (n : Nat) (c : Fin (4 * n)) (side : CC5Side) :
    Function.Injective (pvEdge n c side) :=
  (pvSym2Map_injective n c side).comp certEdgeFun_injective

/-- Selected internal edges at `(c, side)`. -/
def pvSelSet (n : Nat) (M : Cubic.Matching.PerfectMatchingEdges (cc5Lift n))
    (c : Fin (4 * n)) (side : CC5Side) : Finset (Sym2 (CC5Vertex n)) :=
  (Finset.univ.filter (fun k : Fin 35 => pvSel n M c side k)).image
    (pvEdge n c side)

/-- Selected internal edges incident to the pole vertex of `v`. -/
def pvSelAt (n : Nat) (M : Cubic.Matching.PerfectMatchingEdges (cc5Lift n))
    (c : Fin (4 * n)) (side : CC5Side) (v : Fin 25) :
    Finset (Sym2 (CC5Vertex n)) :=
  (pvSelSet n M c side).filter
    (fun e => pvEmb n c side v ∈ e)

theorem pv_mem_iff (n : Nat) (_M : Cubic.Matching.PerfectMatchingEdges (cc5Lift n))
    (c : Fin (4 * n)) (side : CC5Side) (v : Fin 25) (k : Fin 35)
    (a b : Nat) (ha : a < 25) (hb : b < 25)
    (hget : certEdgePairs[k.val]? = some (a, b)) :
    (pvEmb n c side v ∈ pvEdge n c side k) ↔
      (v.val = a ∨ v.val = b) := by
  have hfun := pv_certEdgeFun_eq k.val k.isLt a b hget
  have heq : (⟨k.val, k.isLt⟩ : Fin 35) = k := Fin.ext rfl
  rw [heq] at hfun
  simp only [pvEdge, hfun, Sym2.map_mk, Sym2.mem_iff]
  constructor
  · rintro (h | h)
    · left
      have hinj := pvEmb_injective n c side h
      rw [Fin.ext_iff, pv_cast_val a ha] at hinj
      exact hinj
    · right
      have hinj := pvEmb_injective n c side h
      rw [Fin.ext_iff, pv_cast_val b hb] at hinj
      exact hinj
  · rintro (h | h)
    · left
      have hveq : v = Fin.ofNat 25 a := by
        rw [Fin.ext_iff, pv_cast_val a ha]
        exact h
      exact congrArg (pvEmb n c side) hveq
    · right
      have hveq : v = Fin.ofNat 25 b := by
        rw [Fin.ext_iff, pv_cast_val b hb]
        exact h
      exact congrArg (pvEmb n c side) hveq

theorem pv_incr_eq (n : Nat) (M : Cubic.Matching.PerfectMatchingEdges (cc5Lift n))
    (c : Fin (4 * n)) (side : CC5Side) (v : Fin 25) (k : Fin 35) :
    pvIncr v (pvBits n M c side) k.val =
      (if (pvSel n M c side k = true ∧
        (pvEmb n c side v ∈ pvEdge n c side k)) then 1 else 0) := by
  have hk : k.val < 35 := k.isLt
  have hlen : k.val < certEdgePairs.length := by
    rw [certEdgePairs_length]
    exact hk
  obtain ⟨ab, hab⟩ : ∃ ab, certEdgePairs[k.val]'hlen = ab := ⟨_, rfl⟩
  obtain ⟨a, b⟩ := ab
  have hget : certEdgePairs[k.val]? = some (a, b) :=
    List.getElem?_eq_some_iff.mpr ⟨hlen, hab⟩
  have hmem := pv_pair_mem_of_get k.val a b hget
  have hab := pv_certVals_lt (a, b) hmem
  have htestB : ((((pvBits n M c side >>> k.val.toUInt64) &&&
      (1 : UInt64)) != 0)) = pvSel n M c side k := by
    have h := pv_row_test n M c side k.val hk
    have heq : (⟨k.val, hk⟩ : Fin 35) = k := Fin.ext rfl
    rw [heq] at h
    cases ht : ((((pvBits n M c side >>> k.val.toUInt64) &&&
      (1 : UInt64)) != 0)) <;> cases hP : pvSel n M c side k <;> simp_all
  have hmemB : ((v.val == a || v.val == b)) =
      decide (pvEmb n c side v ∈ pvEdge n c side k) := by
    have h1 : ((v.val == a || v.val == b) = true) ↔
        (v.val = a ∨ v.val = b) := by
      rw [Bool.or_eq_true, beq_iff_eq, beq_iff_eq]
    have h2 := pv_mem_iff n M c side v k a b hab.1 hab.2 hget
    cases hi : (v.val == a || v.val == b) with
    | true =>
      have hm : pvEmb n c side v ∈ pvEdge n c side k :=
        h2.mpr (h1.mp hi)
      exact (decide_eq_true hm).symm
    | false =>
      have hm : ¬ pvEmb n c side v ∈ pvEdge n c side k := by
        intro hmcon
        exact absurd (h1.mpr (h2.mp hmcon)) (by rw [hi]; decide)
      exact (decide_eq_false hm).symm
  simp only [pvIncr, htestB, hget, hmemB]
  by_cases hP : (pvSel n M c side k) = true <;>
    by_cases hQ : (decide (pvEmb n c side v ∈ pvEdge n c side k)) = true <;>
    simp_all

theorem pv_sum_eq_card (v : Fin 25) (n : Nat) (M : Cubic.Matching.PerfectMatchingEdges (cc5Lift n))
    (c : Fin (4 * n)) (side : CC5Side) :
    ∑ i ∈ Finset.range 35, pvIncr v (pvBits n M c side) i =
      (pvSelAt n M c side v).card := by
  have hper : ∀ k : Fin 35, pvIncr v (pvBits n M c side) k.val =
      (if (pvSel n M c side k = true ∧
        (pvEmb n c side v ∈ pvEdge n c side k)) then 1 else 0) :=
    fun k => pv_incr_eq n M c side v k
  rw [Finset.sum_range]
  trans ∑ k : Fin 35, (if (pvSel n M c side k = true ∧
    (pvEmb n c side v ∈ pvEdge n c side k)) then 1 else 0)
  · exact Finset.sum_congr rfl (fun k _ => hper k)
  · rw [← Finset.card_filter]
    have himg : (Finset.univ.filter (fun k : Fin 35 =>
        (pvSel n M c side k = true ∧
          pvEmb n c side v ∈ pvEdge n c side k))).image
        (pvEdge n c side) = pvSelAt n M c side v := by
      ext e
      simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ,
        true_and, pvSelAt, pvSelSet]
      constructor
      · rintro ⟨k, ⟨hP, hmem⟩, rfl⟩
        exact ⟨⟨k, hP, rfl⟩, hmem⟩
      · rintro ⟨⟨k, hP, rfl⟩, hmem⟩
        exact ⟨k, ⟨hP, hmem⟩, rfl⟩
    rw [← himg, Finset.card_image_of_injective _ (pvEdge_injective n c side)]

/-! Graph restriction theory: selected counts from the unique `M`-edge. -/

theorem pv_unique_edge (n : Nat) (M : Cubic.Matching.PerfectMatchingEdges (cc5Lift n))
    (vtx : CC5Vertex n) :
    ∃ eStar : Sym2 (CC5Vertex n),
      M.val.filter (fun e => vtx ∈ e) = {eStar} :=
  Finset.card_eq_one.mp (M.property.2 vtx)

theorem pv_star_mem (n : Nat) (M : Cubic.Matching.PerfectMatchingEdges (cc5Lift n))
    (vtx : CC5Vertex n) (eStar : Sym2 (CC5Vertex n))
    (hU : M.val.filter (fun e => vtx ∈ e) = {eStar}) :
    eStar ∈ M.val ∧ vtx ∈ eStar := by
  have hmem : eStar ∈ M.val.filter (fun e => vtx ∈ e) := by
    rw [hU]
    exact Finset.mem_singleton_self eStar
  exact Finset.mem_filter.mp hmem

theorem pv_star_unique (n : Nat) (M : Cubic.Matching.PerfectMatchingEdges (cc5Lift n))
    (vtx : CC5Vertex n) (eStar : Sym2 (CC5Vertex n))
    (hU : M.val.filter (fun e => vtx ∈ e) = {eStar})
    (e : Sym2 (CC5Vertex n)) (heM : e ∈ M.val) (hpole : vtx ∈ e) :
    e = eStar := by
  have hmem : e ∈ M.val.filter (fun e => vtx ∈ e) :=
    Finset.mem_filter.mpr ⟨heM, hpole⟩
  rw [hU] at hmem
  exact Finset.mem_singleton.mp hmem

theorem pvSelSet_sub (n : Nat) (M : Cubic.Matching.PerfectMatchingEdges (cc5Lift n))
    (c : Fin (4 * n)) (side : CC5Side) :
    pvSelSet n M c side ⊆ M.val := by
  intro e he
  simp only [pvSelSet, Finset.mem_image, Finset.mem_filter,
    Finset.mem_univ, true_and] at he
  obtain ⟨k, hP, rfl⟩ := he
  exact of_decide_eq_true hP

theorem pvSelSet_internal (n : Nat) (M : Cubic.Matching.PerfectMatchingEdges (cc5Lift n))
    (c : Fin (4 * n)) (side : CC5Side) :
    pvSelSet n M c side ⊆ cc5ColInternalEdges n c side := by
  intro e he
  simp only [pvSelSet, Finset.mem_image, Finset.mem_filter,
    Finset.mem_univ, true_and] at he
  obtain ⟨k, _, rfl⟩ := he
  simp only [cc5ColInternalEdges, pvEdge]
  exact Finset.mem_image.mpr ⟨certEdgeFun k, certEdgeFun_mem k, rfl⟩

theorem pv_internal_selected (n : Nat) (M : Cubic.Matching.PerfectMatchingEdges (cc5Lift n))
    (c : Fin (4 * n)) (side : CC5Side) (eStar : Sym2 (CC5Vertex n))
    (hint : eStar ∈ cc5ColInternalEdges n c side)
    (heM : eStar ∈ M.val) :
    ∃ k : Fin 35, pvSel n M c side k = true ∧
      pvEdge n c side k = eStar := by
  simp only [cc5ColInternalEdges] at hint
  obtain ⟨e0, he0, heq⟩ := Finset.mem_image.mp hint
  have he0' : e0 ∈ (Finset.univ : Finset (Fin 35)).image certEdgeFun := by
    rw [← certEdgeFun_image_eq] at he0
    exact he0
  obtain ⟨k, _, hk⟩ := Finset.mem_image.mp he0'
  refine ⟨k, ?_, ?_⟩
  · have hedge : pvEdge n c side k = eStar := by
      simp only [pvEdge, hk]
      exact heq
    have hmem : pvEdge n c side k ∈ M.val := by
      rw [hedge]
      exact heM
    simp only [pvSel]
    exact decide_eq_true hmem
  · simp only [pvEdge, hk]
    exact heq

theorem pv_SelAt_eq (n : Nat) (M : Cubic.Matching.PerfectMatchingEdges (cc5Lift n))
    (c : Fin (4 * n)) (side : CC5Side) (v : Fin 25)
    (eStar : Sym2 (CC5Vertex n))
    (hU : M.val.filter (fun e => pvEmb n c side v ∈ e) = {eStar}) :
    pvSelAt n M c side v =
      (if eStar ∈ cc5ColInternalEdges n c side then {eStar} else ∅) := by
  have huniq : ∀ e : Sym2 (CC5Vertex n), e ∈ M.val →
      pvEmb n c side v ∈ e → e = eStar :=
    fun e heM hpole => pv_star_unique n M _ _ hU e heM hpole
  obtain ⟨heMStar, hpoleStar⟩ := pv_star_mem n M _ _ hU
  by_cases hint : eStar ∈ cc5ColInternalEdges n c side
  · rw [ite_eq_left hint]
    have hSelStar : eStar ∈ pvSelSet n M c side := by
      obtain ⟨k, hP, hk⟩ := pv_internal_selected n M c side eStar hint heMStar
      simp only [pvSelSet, Finset.mem_image, Finset.mem_filter,
        Finset.mem_univ, true_and]
      exact ⟨k, hP, hk⟩
    ext e
    simp only [pvSelAt, Finset.mem_filter, Finset.mem_singleton]
    constructor
    · rintro ⟨heSel, hpole⟩
      exact huniq e (pvSelSet_sub n M c side heSel) hpole
    · intro heq
      rw [heq]
      exact ⟨hSelStar, hpoleStar⟩
  · rw [ite_eq_right hint, Finset.eq_empty_iff_forall_notMem]
    intro e he
    simp only [pvSelAt, Finset.mem_filter] at he
    obtain ⟨heSel, hpole⟩ := he
    have heq : e = eStar :=
      huniq e (pvSelSet_sub n M c side heSel) hpole
    exact hint (heq ▸ pvSelSet_internal n M c side heSel)

theorem pv_SelAt_card (n : Nat) (M : Cubic.Matching.PerfectMatchingEdges (cc5Lift n))
    (c : Fin (4 * n)) (side : CC5Side) (v : Fin 25)
    (eStar : Sym2 (CC5Vertex n))
    (hU : M.val.filter (fun e => pvEmb n c side v ∈ e) = {eStar}) :
    (pvSelAt n M c side v).card =
      (if eStar ∈ cc5ColInternalEdges n c side then 1 else 0) := by
  rw [pv_SelAt_eq n M c side v eStar hU]
  split <;> simp

/-- Nonterminal pole vertices see only internal neighbours, so their
unique `M`-edge is internal. Uses the tracked
`cc5Lift_neighborFinset_nonterminal` classification. -/
theorem pv_nonterminal_internal (n : Nat) (hn : 2 ≤ n)
    (M : Cubic.Matching.PerfectMatchingEdges (cc5Lift n)) (c : Fin (4 * n)) (side : CC5Side)
    (v : Fin 25) (hv : ∀ t : DTerminal, v ≠ dTerminalVertex t)
    (eStar : Sym2 (CC5Vertex n))
    (hU : M.val.filter (fun e => pvEmb n c side v ∈ e) = {eStar}) :
    eStar ∈ cc5ColInternalEdges n c side := by
  have hpos : 0 < 4 * n := by omega
  have hne : NeZero (4 * n) := ⟨Nat.ne_of_gt hpos⟩
  have heq : cc5Lift n = SimpleGraph.fromRel (cc5LiftRel n) := by
    dsimp [cc5Lift]
    rw [dite_eq_left hpos]
  obtain ⟨heM, hpole⟩ := pv_star_mem n M _ _ hU
  obtain ⟨x, y, rfl⟩ := sym2_exists eStar
  rw [Sym2.mem_iff] at hpole
  have hAdj : (cc5Lift n).Adj x y := by
    have hmem : s(x, y) ∈ (cc5Lift n).edgeSet :=
      SimpleGraph.mem_edgeFinset.mp (M.property.1 heM)
    exact (SimpleGraph.mem_edgeSet _).mp hmem
  have hInt : ∀ w : CC5Vertex n, (cc5Lift n).Adj (pvEmb n c side v) w →
      s(pvEmb n c side v, w) ∈ cc5ColInternalEdges n c side := by
    intro w hadj
    have hadjR : (SimpleGraph.fromRel (cc5LiftRel n)).Adj
        (pvEmb n c side v) w := by
      rw [← heq]
      exact hadj
    obtain ⟨j, s', u'⟩ := w
    let hdec : DecidableRel
        (SimpleGraph.fromRel (cc5LiftRel n)).Adj := Classical.decRel _
    have hmemN : (⟨j, s', u'⟩ : CC5Vertex n) ∈
        (SimpleGraph.fromRel (cc5LiftRel n)).neighborFinset
          ⟨c, side, v⟩ :=
      (SimpleGraph.mem_neighborFinset _ _ _).mpr hadjR
    rw [cc5Lift_neighborFinset_nonterminal n hn c side v
      (fun t heq => hv t heq)] at hmemN
    obtain ⟨u'', hadjD, heqU⟩ := Finset.mem_image.mp hmemN
    have hadjD' : dGraph.Adj v u'' :=
      (SimpleGraph.mem_neighborFinset _ _ _).mp hadjD
    have he0 : s(v, u'') ∈ dInternalEdges :=
      (dGraph_adj_iff v u'').mp hadjD'
    simp only [cc5ColInternalEdges]
    refine Finset.mem_image.mpr ⟨s(v, u''), he0, ?_⟩
    simp only [Sym2.map_mk]
    rw [heqU]
  rcases hpole with hpx | hpy
  · subst hpx
    exact hInt y hAdj
  · subst hpy
    have hAdjS : (cc5Lift n).Adj (pvEmb n c side v) x := hAdj.symm
    have hmem : s(pvEmb n c side v, x) ∈ cc5ColInternalEdges n c side :=
      hInt x hAdjS
    rwa [Sym2.eq_swap] at hmem

/-- Terminal-index agreement at terminal vertices (mirrors the scratch transfer). -/
theorem pv_terminalBitPos_some :
    ∀ t : DTerminal,
      terminalBitPos (dTerminalVertex t) = some (certTerminalBitIndex t) := by
  decide

/-- Terminal-index agreement outside terminal vertices (mirrors the scratch transfer). -/
theorem pv_terminalBitPos_none :
    ∀ v : Fin 25,
      terminalBitPos v = none ↔ ∀ t : DTerminal, v ≠ dTerminalVertex t := by
  decide

theorem pv_deg_expected (n : Nat) (hn : 2 ≤ n)
    (M : Cubic.Matching.PerfectMatchingEdges (cc5Lift n)) (c : Fin (4 * n)) (side : CC5Side)
    (mask : UInt32) (hmask : attemptMaskMatches n M c side mask) (v : Fin 25) :
    vertexDegreeInMatching v (pvBits n M c side) =
      (match terminalBitPos v with
      | some pos =>
        if (mask >>> pos.val.toUInt32) &&& (1 : UInt32) == (1 : UInt32) then
          0
        else 1
      | none => 1) := by
  obtain ⟨eStar, hU⟩ := pv_unique_edge n M (pvEmb n c side v)
  rw [pv_deg_eq_sum, pv_sum_eq_card, pv_SelAt_card n M c side v eStar hU]
  obtain ⟨heMStar, hpoleStar⟩ := pv_star_mem n M _ _ hU
  by_cases hterm : ∃ t : DTerminal, v = dTerminalVertex t
  · obtain ⟨t, rfl⟩ := hterm
    simp only [pv_terminalBitPos_some]
    have hbit : ((((mask >>> (certTerminalBitIndex t).val.toUInt32) &&&
        (1 : UInt32)) == (1 : UInt32))) = true ↔
        attemptExposed n M c side t := by
      rw [beq_iff_eq]
      exact hmask t
    have hint : (eStar ∈ cc5ColInternalEdges n c side) ↔
        ¬ attemptExposed n M c side t := by
      constructor
      · intro hmem hexp
        obtain ⟨e, heM, hpole, hnotint⟩ := hexp
        have heq : e = eStar := pv_star_unique n M _ _ hU e heM hpole
        rw [heq] at hnotint
        exact hnotint hmem
      · intro hnot
        by_contra hcon
        exact hnot ⟨eStar, heMStar, hpoleStar, hcon⟩
    by_cases hexp : attemptExposed n M c side t
    · have hni : eStar ∉ cc5ColInternalEdges n c side :=
        fun h => hint.mp h hexp
      rw [ite_eq_right hni, ite_eq_left (hbit.mpr hexp)]
    · have hpi : eStar ∈ cc5ColInternalEdges n c side :=
        hint.mpr hexp
      have hbitF : ¬ (((((mask >>> (certTerminalBitIndex t).val.toUInt32) &&&
          (1 : UInt32)) == (1 : UInt32))) = true) := by
        intro hcon
        exact hexp (hbit.mp hcon)
      rw [ite_eq_left hpi, ite_eq_right hbitF]
  · have hv : ∀ t : DTerminal, v ≠ dTerminalVertex t := by
      intro t ht
      exact hterm ⟨t, ht⟩
    have hnone : terminalBitPos v = none :=
      (pv_terminalBitPos_none v).mpr hv
    have hint : eStar ∈ cc5ColInternalEdges n c side :=
      pv_nonterminal_internal n hn M c side v hv eStar hU
    simp only [ite_eq_left hint, hnone]

/-- Expected degree function, mirroring `isDPoleMatchingValid`'s body. -/
def pvExpected (mask : UInt32) (v : Fin 25) : Nat :=
  match terminalBitPos v with
  | some pos =>
    if (mask >>> pos.val.toUInt32) &&& (1 : UInt32) == (1 : UInt32) then
      0
    else 1
  | none => 1

theorem pv_valid_outer (mask : UInt32) (bits : UInt64)
    (hdeg : ∀ v : Fin 25, vertexDegreeInMatching v bits =
      (match terminalBitPos v with
      | some pos =>
        if (mask >>> pos.val.toUInt32) &&& (1 : UInt32) == (1 : UInt32) then
          0
        else 1
      | none => 1)) :
    isDPoleMatchingValid bits mask = true := by
  have hdeg' : ∀ v : Fin 25,
      vertexDegreeInMatching v bits = pvExpected mask v := by
    intro v
    rw [hdeg v]
    rfl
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
  simp only [pvExpected, e0, e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, e11,
    e12, e13, e14, e15, e16, e17, e18, e19, e20, e21, e22, e23, e24,
    bne_self_eq_false]
  simp

theorem attempt_pole_valid_gap (n : Nat) (hn : 2 ≤ n)
    (M : Cubic.Matching.PerfectMatchingEdges (cc5Lift n)) (c : Fin (4 * n)) (side : CC5Side) :
    ∃ mask : UInt32, attemptMaskMatches n M c side mask ∧
      ∃ bits : UInt64, isDPoleMatchingValid bits mask = true := by
  obtain ⟨mask, hmask⟩ := attempt_mask_exists n M c side
  refine ⟨mask, hmask, pvBits n M c side, ?_⟩
  exact pv_valid_outer mask (pvBits n M c side)
    (pv_deg_expected n hn M c side mask hmask)










/-! ## Mask parity and rung agreement (mask-level reflection core)

For the witness reflection (handoff I2), the first step after pole validity
is purely mask-level: the exposed pattern of an arbitrary perfect matching
has odd weight (so it lies in the `poolMask` pools), and both pole sides of
a column share their `w` bit (so one `Fin 2` witness serves both sides).
Neither fact needs the 146-row edge-bits enumeration. -/

/-- Decidability instance for the exposed predicate, so filters and
`if`-statements over it elaborate uniformly. -/
instance attemptExposedDecidableInst (n : Nat) (M : Cubic.Matching.PerfectMatchingEdges (cc5Lift n))
    (c : Fin (4 * n)) (side : CC5Side) (t : DTerminal) :
    Decidable (attemptExposed n M c side t) :=
  attemptExposedDecidable n M c side t

/-- All certificate edges join two distinct pole vertices. -/
theorem pv_pair_ne : ∀ p ∈ certEdgePairs, p.1 ≠ p.2 := by
  decide

/-- Every certificate matching row joins two distinct `Fin 25` vertices.
Proved through the verified `certEdgePairs` enumeration rather than by
deciding `Sym2` equalities in the kernel. -/
theorem certEdgeFun_ne (k : Fin 35) :
    ∃ a b : Fin 25, a ≠ b ∧ certEdgeFun k = s(a, b) := by
  have hlen : k.val < certEdgePairs.length := by
    rw [certEdgePairs_length]
    exact k.isLt
  obtain ⟨a, b, hget⟩ : ∃ a b : Nat,
      certEdgePairs[k.val]? = some (a, b) := by
    refine ⟨(certEdgePairs[k.val]'hlen).1,
      (certEdgePairs[k.val]'hlen).2, ?_⟩
    have hgg : certEdgePairs[k.val]?
        = some (certEdgePairs[k.val]'hlen) :=
      List.getElem?_eq_getElem hlen
    rw [hgg]
  have hmem := pv_pair_mem_of_get k.val a b hget
  have hne := pv_pair_ne (a, b) hmem
  have hab := pv_certVals_lt (a, b) hmem
  refine ⟨Fin.ofNat 25 a, Fin.ofNat 25 b, ?_, ?_⟩
  · intro hcon
    apply hne
    have hval := congrArg Fin.val hcon
    rwa [pv_cast_val a hab.1, pv_cast_val b hab.2] at hval
  · exact pv_certEdgeFun_eq k.val k.isLt a b hget

/-- Filter cardinality as a sum of indicators. -/
theorem pv_filter_card_sum {α : Type*} (s : Finset α) (p : α → Prop)
    [DecidablePred p] :
    (s.filter p).card = ∑ v ∈ s, (if p v then (1 : Nat) else 0) := by
  rw [Finset.card_eq_sum_ones, Finset.sum_filter]

/-- Double counting: summing the selected-edge incidences over all pole
vertices counts every selected internal edge twice. -/
theorem pvSelAt_sum_card (n : Nat) (M : Cubic.Matching.PerfectMatchingEdges (cc5Lift n))
    (c : Fin (4 * n)) (side : CC5Side) :
    ∑ v : Fin 25, (pvSelAt n M c side v).card
      = 2 * (pvSelSet n M c side).card := by
  have hone : ∀ v : Fin 25, (pvSelAt n M c side v).card
      = ∑ e ∈ pvSelSet n M c side,
        (if pvEmb n c side v ∈ e then (1 : Nat) else 0) := by
    intro v
    unfold pvSelAt
    exact pv_filter_card_sum _ _
  have htwo : ∀ e ∈ pvSelSet n M c side,
      (∑ v : Fin 25, (if pvEmb n c side v ∈ e then (1 : Nat) else 0)) = 2 := by
    intro e he
    obtain ⟨k, -, rfl⟩ := Finset.mem_image.mp he
    obtain ⟨a, b, hne, hfun⟩ := certEdgeFun_ne k
    have hmap : pvEdge n c side k
        = s(pvEmb n c side a, pvEmb n c side b) := by
      show Sym2.map (pvEmb n c side) (certEdgeFun k) = _
      rw [hfun, Sym2.map_mk]
    have hset : Finset.univ.filter
        (fun v : Fin 25 => pvEmb n c side v ∈ pvEdge n c side k) = {a, b} := by
      ext v
      simp only [Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.mem_insert, Finset.mem_singleton]
      rw [hmap, Sym2.mem_iff]
      constructor
      · rintro (h | h)
        · exact Or.inl (pvEmb_injective n c side h)
        · exact Or.inr (pvEmb_injective n c side h)
      · rintro (rfl | rfl)
        · exact Or.inl rfl
        · exact Or.inr rfl
    have hrw : (∑ v : Fin 25,
        (if pvEmb n c side v ∈ pvEdge n c side k then (1 : Nat) else 0))
        = (Finset.univ.filter
          (fun v : Fin 25 => pvEmb n c side v ∈ pvEdge n c side k)).card :=
      (pv_filter_card_sum _ _).symm
    rw [hrw, hset, Finset.card_pair hne]
  simp_rw [hone]
  rw [Finset.sum_comm]
  trans ∑ _e ∈ pvSelSet n M c side, (2 : Nat)
  · exact Finset.sum_congr rfl (fun e he => htwo e he)
  · have h1 : (∑ _e ∈ pvSelSet n M c side, (1 : Nat))
        = (pvSelSet n M c side).card :=
      (Finset.card_eq_sum_ones _).symm
    have h2 : (∑ _e ∈ pvSelSet n M c side, (2 : Nat))
        = (∑ _e ∈ pvSelSet n M c side, (1 : Nat))
          + (∑ _e ∈ pvSelSet n M c side, (1 : Nat)) := by
      rw [← Finset.sum_add_distrib]
    rw [h2, h1]
    exact (two_mul _).symm

/-- The expected degree at a terminal vertex is determined by its exposed
status. -/
theorem pvExpected_at_terminal (n : Nat) (M : Cubic.Matching.PerfectMatchingEdges (cc5Lift n))
    (c : Fin (4 * n)) (side : CC5Side) (mask : UInt32)
    (hmask : attemptMaskMatches n M c side mask) (t : DTerminal) :
    pvExpected mask (dTerminalVertex t)
      = (if attemptExposed n M c side t then (0 : Nat) else 1) := by
  have hbit := hmask t
  simp only [pvExpected, pv_terminalBitPos_some]
  by_cases h : attemptExposed n M c side t
  · have hb : ((((mask >>> (certTerminalBitIndex t).val.toUInt32) &&&
        (1 : UInt32)) == (1 : UInt32)) = true) :=
      beq_iff_eq.mpr (hbit.mpr h)
    rw [ite_eq_left hb, ite_eq_left h]
  · have hb : ((((mask >>> (certTerminalBitIndex t).val.toUInt32) &&&
        (1 : UInt32)) == (1 : UInt32)) = true) → False :=
      fun hc => h (hbit.mp (beq_iff_eq.mp hc))
    rw [ite_eq_right hb, ite_eq_right h]

/-- The expected degrees sum to `25 - k` where `k` is the number of exposed
terminals. -/
theorem pvExpected_sum (n : Nat) (M : Cubic.Matching.PerfectMatchingEdges (cc5Lift n))
    (c : Fin (4 * n)) (side : CC5Side) (mask : UInt32)
    (hmask : attemptMaskMatches n M c side mask) :
    ∑ v : Fin 25, pvExpected mask v
      = 25 - (Finset.univ.filter
        (fun t : DTerminal => attemptExposed n M c side t)).card := by
  set T : Finset (Fin 25) := Finset.univ.image dTerminalVertex with hT
  set k : Nat := (Finset.univ.filter
    (fun t : DTerminal => attemptExposed n M c side t)).card with hk
  have hTcard : T.card = 5 := by
    rw [hT, Finset.card_image_of_injective _ dTerminalVertex_injective,
      Finset.card_univ]
    decide
  have hcardU : (Finset.univ : Finset (Fin 25)).card = 25 := by simp
  have hcardD : Fintype.card DTerminal = 5 := by decide
  have hk5 : k ≤ 5 := by
    rw [hk]
    calc (Finset.univ.filter
          (fun t : DTerminal => attemptExposed n M c side t)).card
        ≤ Fintype.card DTerminal := Finset.card_le_univ _
      _ = 5 := hcardD
  have hTsum : ∑ v ∈ T, pvExpected mask v
      = ∑ t : DTerminal,
        (if attemptExposed n M c side t then (0 : Nat) else 1) := by
    rw [hT, Finset.sum_image
      (fun a _ b _ h => dTerminalVertex_injective h)]
    exact Finset.sum_congr rfl
      (fun t _ => pvExpected_at_terminal n M c side mask hmask t)
  have hCsum : ∑ v ∈ Finset.univ \ T, pvExpected mask v
      = (Finset.univ \ T).card := by
    trans ∑ _v ∈ Finset.univ \ T, (1 : Nat)
    · apply Finset.sum_congr rfl
      intro v hv
      have hnot : v ∉ T := (Finset.mem_sdiff.mp hv).2
      have hnone : terminalBitPos v = none := by
        rw [pv_terminalBitPos_none]
        intro t ht
        apply hnot
        rw [hT]
        exact Finset.mem_image.mpr ⟨t, Finset.mem_univ t, ht.symm⟩
      simp only [pvExpected, hnone]
    · exact (Finset.card_eq_sum_ones _).symm
  have hneg : (Finset.univ.filter
      (fun t : DTerminal => ¬ attemptExposed n M c side t)).card
      = ∑ t : DTerminal,
        (if attemptExposed n M c side t then (0 : Nat) else 1) := by
    have hbr : ∀ t : DTerminal,
        (if attemptExposed n M c side t then (0 : Nat) else 1)
          = (if ¬ attemptExposed n M c side t then (1 : Nat) else 0) := by
      intro t
      by_cases h : attemptExposed n M c side t <;> simp [h]
    simp_rw [hbr]
    exact pv_filter_card_sum _ _
  have hadd := Finset.card_filter_add_card_filter_not
    (s := (Finset.univ : Finset DTerminal))
    (p := fun t => attemptExposed n M c side t)
  rw [Finset.card_univ, hcardD] at hadd
  rw [← hk] at hadd
  have hsplit : (∑ v ∈ Finset.univ \ T, pvExpected mask v)
      + (∑ v ∈ T, pvExpected mask v) = ∑ v : Fin 25, pvExpected mask v :=
    Finset.sum_sdiff (Finset.subset_univ T)
  have hCcard : (Finset.univ \ T).card = 20 := by
    rw [Finset.card_sdiff, Finset.inter_univ, hcardU, hTcard]
  omega

/-- The exposed-terminal count of any global perfect matching restriction is
odd: the `25 - k` covered pole vertices form `k`-free pairs. -/
theorem pv_exposed_odd (n : Nat) (hn : 2 ≤ n)
    (M : Cubic.Matching.PerfectMatchingEdges (cc5Lift n)) (c : Fin (4 * n)) (side : CC5Side) :
    Odd (Finset.univ.filter
      (fun t : DTerminal => attemptExposed n M c side t)).card := by
  obtain ⟨mask, hmask⟩ := attempt_mask_exists n M c side
  have hdeg : ∀ v : Fin 25,
      vertexDegreeInMatching v (pvBits n M c side) = pvExpected mask v :=
    fun v => pv_deg_expected n hn M c side mask hmask v
  have hsum : ∑ v : Fin 25, vertexDegreeInMatching v (pvBits n M c side)
      = ∑ v : Fin 25, pvExpected mask v :=
    Finset.sum_congr rfl (fun v _ => hdeg v)
  have hdouble : ∑ v : Fin 25, vertexDegreeInMatching v (pvBits n M c side)
      = 2 * (pvSelSet n M c side).card := by
    rw [← pvSelAt_sum_card n M c side]
    apply Finset.sum_congr rfl
    intro v _
    rw [pv_deg_eq_sum, pv_sum_eq_card]
  have hsumexp := pvExpected_sum n M c side mask hmask
  have hcardD : Fintype.card DTerminal = 5 := by decide
  have hk5 : (Finset.univ.filter
      (fun t : DTerminal => attemptExposed n M c side t)).card ≤ 5 := by
    calc (Finset.univ.filter
          (fun t : DTerminal => attemptExposed n M c side t)).card
        ≤ Fintype.card DTerminal := Finset.card_le_univ _
      _ = 5 := hcardD
  have hadd2 : (Finset.univ.filter
      (fun t : DTerminal => attemptExposed n M c side t)).card
      + 2 * (pvSelSet n M c side).card = 25 := by
    omega
  refine ⟨12 - (pvSelSet n M c side).card, ?_⟩
  omega

/-! ## Rung agreement: both pole sides share their `w` bit

The `w` terminal's unique external edge is the rung, shared by both sides
of one column. Hence `A`-exposed, rung membership, and `B`-exposed coincide.
This lets one `Fin 2` witness serve both sides of a column. -/

/-- The rung lies outside both internal edge sets of its column. -/
lemma pv_rung_not_internal (n : Nat) (hn : 2 ≤ n) (c : Fin (4 * n)) :
    haveI : NeZero (4 * n) := ⟨by omega⟩
    cc5ColRungEdge n c ∉ cc5ColInternalEdges n c .A ∧
    cc5ColRungEdge n c ∉ cc5ColInternalEdges n c .B := by
  have : NeZero (4 * n) := ⟨by omega⟩
  constructor
  · intro h
    rw [cc5ColInternalEdges, Finset.mem_image] at h
    obtain ⟨e0, _, heq⟩ := h
    obtain ⟨x, y, rfl⟩ := sym2_exists e0
    dsimp [cc5ColRungEdge] at heq
    simp only [Sym2.eq_iff] at heq
    rcases heq with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · have hcon := cc5Side_eq_of_eq h2
      cases hcon
    · have hcon := cc5Side_eq_of_eq h1
      cases hcon
  · intro h
    rw [cc5ColInternalEdges, Finset.mem_image] at h
    obtain ⟨e0, _, heq⟩ := h
    obtain ⟨x, y, rfl⟩ := sym2_exists e0
    dsimp [cc5ColRungEdge] at heq
    simp only [Sym2.eq_iff] at heq
    rcases heq with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · have hcon := cc5Side_eq_of_eq h1
      cases hcon
    · have hcon := cc5Side_eq_of_eq h2
      cases hcon

/-- On the `A` side, `w`-exposure is rung membership. -/
theorem pv_w_exposed_iff_rung_A (n : Nat) (hn : 2 ≤ n)
    (M : Cubic.Matching.PerfectMatchingEdges (cc5Lift n)) (c : Fin (4 * n)) :
    haveI : NeZero (4 * n) := ⟨by omega⟩
    attemptExposed n M c .A .w ↔ cc5ColRungEdge n c ∈ M.val := by
  have : NeZero (4 * n) := ⟨by omega⟩
  have hpos : 0 < 4 * n := by omega
  have heq : cc5Lift n = SimpleGraph.fromRel (cc5LiftRel n) := by
    dsimp [cc5Lift]
    rw [dite_eq_left hpos]
  have hmain : ∀ w : CC5Vertex n,
      (cc5Lift n).Adj (attemptPoleVertex n c .A .w) w →
        w = cc5ExtA n c .w ∨
          s(attemptPoleVertex n c .A .w, w) ∈
            cc5ColInternalEdges n c .A := by
    intro w hadj
    have hadjR : (SimpleGraph.fromRel (cc5LiftRel n)).Adj
        (attemptPoleVertex n c .A .w) w := by
      rw [← heq]
      exact hadj
    let hdec : DecidableRel
      (SimpleGraph.fromRel (cc5LiftRel n)).Adj := Classical.decRel _
    have hmemN : w ∈ (SimpleGraph.fromRel (cc5LiftRel n)).neighborFinset
        (⟨c, .A, dTerminalVertex .w⟩ : CC5Vertex n) :=
      (SimpleGraph.mem_neighborFinset _ _ _).mpr hadjR
    rw [cc5Lift_neighborFinset_terminal_A n hn c .w] at hmemN
    have hOr := Finset.mem_union.mp hmemN
    rcases hOr with himg | hsing
    · have hex : ∃ u', u' ∈ dGraph.neighborFinset (dTerminalVertex .w) ∧
          (⟨c, .A, u'⟩ : CC5Vertex n) = w :=
        Finset.mem_image.mp himg
      obtain ⟨u', hu', heqU⟩ := hex
      right
      have hadjD : dGraph.Adj (dTerminalVertex .w) u' :=
        (SimpleGraph.mem_neighborFinset _ _ _).mp hu'
      have he0 : s(dTerminalVertex .w, u') ∈ dInternalEdges :=
        (dGraph_adj_iff _ _).mp hadjD
      simp only [cc5ColInternalEdges]
      refine Finset.mem_image.mpr ⟨s(dTerminalVertex .w, u'), he0, ?_⟩
      simp only [Sym2.map_mk, ← heqU, attemptPoleVertex]
    · left
      exact Finset.mem_singleton.mp hsing
  constructor
  · rintro ⟨e, heM, hpole, hnot⟩
    obtain ⟨x, y, rfl⟩ := sym2_exists e
    rw [Sym2.mem_iff] at hpole
    have hAdj : (cc5Lift n).Adj x y := by
      have hmem : s(x, y) ∈ (cc5Lift n).edgeSet :=
        SimpleGraph.mem_edgeFinset.mp (M.property.1 heM)
      exact (SimpleGraph.mem_edgeSet _).mp hmem
    rcases hpole with hpx | hpy
    · subst hpx
      rcases hmain y hAdj with hW | hInt
      · have heq2 : s(attemptPoleVertex n c .A .w, y)
            = cc5ColRungEdge n c := by
          rw [hW]
          rfl
        rw [heq2] at heM
        exact heM
      · exact absurd hInt hnot
    · subst hpy
      have hAdjS : (cc5Lift n).Adj (attemptPoleVertex n c .A .w) x :=
        hAdj.symm
      rcases hmain x hAdjS with hW | hInt
      · have heq2 : s(x, attemptPoleVertex n c .A .w)
            = cc5ColRungEdge n c := by
          rw [hW, Sym2.eq_swap]
          rfl
        rw [heq2] at heM
        exact heM
      · rw [Sym2.eq_swap] at hInt
        exact absurd hInt hnot
  · intro hrung
    refine ⟨cc5ColRungEdge n c, hrung, ?_, ?_⟩
    · exact Sym2.mem_mk_left _ _
    · exact (pv_rung_not_internal n hn c).1

/-- On the `B` side, `w`-exposure is rung membership. -/
theorem pv_w_exposed_iff_rung_B (n : Nat) (hn : 2 ≤ n)
    (M : Cubic.Matching.PerfectMatchingEdges (cc5Lift n)) (c : Fin (4 * n)) :
    haveI : NeZero (4 * n) := ⟨by omega⟩
    attemptExposed n M c .B .w ↔ cc5ColRungEdge n c ∈ M.val := by
  have : NeZero (4 * n) := ⟨by omega⟩
  have hpos : 0 < 4 * n := by omega
  have heq : cc5Lift n = SimpleGraph.fromRel (cc5LiftRel n) := by
    dsimp [cc5Lift]
    rw [dite_eq_left hpos]
  have hmain : ∀ w : CC5Vertex n,
      (cc5Lift n).Adj (attemptPoleVertex n c .B .w) w →
        w = cc5ExtB n c .w ∨
          s(attemptPoleVertex n c .B .w, w) ∈
            cc5ColInternalEdges n c .B := by
    intro w hadj
    have hadjR : (SimpleGraph.fromRel (cc5LiftRel n)).Adj
        (attemptPoleVertex n c .B .w) w := by
      rw [← heq]
      exact hadj
    let hdec : DecidableRel
      (SimpleGraph.fromRel (cc5LiftRel n)).Adj := Classical.decRel _
    have hmemN : w ∈ (SimpleGraph.fromRel (cc5LiftRel n)).neighborFinset
        (⟨c, .B, dTerminalVertex .w⟩ : CC5Vertex n) :=
      (SimpleGraph.mem_neighborFinset _ _ _).mpr hadjR
    rw [cc5Lift_neighborFinset_terminal_B n hn c .w] at hmemN
    have hOr := Finset.mem_union.mp hmemN
    rcases hOr with himg | hsing
    · have hex : ∃ u', u' ∈ dGraph.neighborFinset (dTerminalVertex .w) ∧
          (⟨c, .B, u'⟩ : CC5Vertex n) = w :=
        Finset.mem_image.mp himg
      obtain ⟨u', hu', heqU⟩ := hex
      right
      have hadjD : dGraph.Adj (dTerminalVertex .w) u' :=
        (SimpleGraph.mem_neighborFinset _ _ _).mp hu'
      have he0 : s(dTerminalVertex .w, u') ∈ dInternalEdges :=
        (dGraph_adj_iff _ _).mp hadjD
      simp only [cc5ColInternalEdges]
      refine Finset.mem_image.mpr ⟨s(dTerminalVertex .w, u'), he0, ?_⟩
      simp only [Sym2.map_mk, ← heqU, attemptPoleVertex]
    · left
      exact Finset.mem_singleton.mp hsing
  constructor
  · rintro ⟨e, heM, hpole, hnot⟩
    obtain ⟨x, y, rfl⟩ := sym2_exists e
    rw [Sym2.mem_iff] at hpole
    have hAdj : (cc5Lift n).Adj x y := by
      have hmem : s(x, y) ∈ (cc5Lift n).edgeSet :=
        SimpleGraph.mem_edgeFinset.mp (M.property.1 heM)
      exact (SimpleGraph.mem_edgeSet _).mp hmem
    rcases hpole with hpx | hpy
    · subst hpx
      rcases hmain y hAdj with hW | hInt
      · have heq2 : s(attemptPoleVertex n c .B .w, y)
            = cc5ColRungEdge n c := by
          rw [hW, Sym2.eq_swap]
          rfl
        rw [heq2] at heM
        exact heM
      · exact absurd hInt hnot
    · subst hpy
      have hAdjS : (cc5Lift n).Adj (attemptPoleVertex n c .B .w) x :=
        hAdj.symm
      rcases hmain x hAdjS with hW | hInt
      · have heq2 : s(x, attemptPoleVertex n c .B .w)
            = cc5ColRungEdge n c := by
          rw [hW]
          rfl
        rw [heq2] at heM
        exact heM
      · rw [Sym2.eq_swap] at hInt
        exact absurd hInt hnot
  · intro hrung
    refine ⟨cc5ColRungEdge n c, hrung, ?_, ?_⟩
    · exact Sym2.mem_mk_right _ _
    · exact (pv_rung_not_internal n hn c).2

/-- Both pole sides of a column share their `w` bit. -/
theorem pv_w_agree (n : Nat) (hn : 2 ≤ n)
    (M : Cubic.Matching.PerfectMatchingEdges (cc5Lift n)) (c : Fin (4 * n)) :
    attemptExposed n M c .A .w ↔ attemptExposed n M c .B .w := by
  have : NeZero (4 * n) := ⟨by omega⟩
  rw [pv_w_exposed_iff_rung_A n hn M c, pv_w_exposed_iff_rung_B n hn M c]

/-! ## General boundary classification and seam agreement

Every terminal's unique external edge is `cc5ExtA`/`cc5ExtB`. Exposure is
membership of the corresponding boundary edge in `M`, modulo the edge lying
outside the internal set (the ten endpoint facts below). Seam agreement
follows: the two endpoints of a seam edge share their exposed status. This
is the graph-theoretic core of chaining (gap R3); only the lane-word
computation remains open. -/

/-- On the `A` side, exposure is boundary-edge membership. -/
theorem pv_exposed_iff_boundary_A (n : Nat) (hn : 2 ≤ n) [NeZero (4 * n)]
    (M : Cubic.Matching.PerfectMatchingEdges (cc5Lift n)) (c : Fin (4 * n)) (t : DTerminal)
    (hnot : s(attemptPoleVertex n c .A t, cc5ExtA n c t) ∉
      cc5ColInternalEdges n c .A) :
    attemptExposed n M c .A t ↔
      s(attemptPoleVertex n c .A t, cc5ExtA n c t) ∈ M.val := by
  have hpos : 0 < 4 * n := by omega
  have heq : cc5Lift n = SimpleGraph.fromRel (cc5LiftRel n) := by
    dsimp [cc5Lift]
    rw [dite_eq_left hpos]
  have hmain : ∀ w : CC5Vertex n,
      (cc5Lift n).Adj (attemptPoleVertex n c .A t) w →
        w = cc5ExtA n c t ∨
          s(attemptPoleVertex n c .A t, w) ∈
            cc5ColInternalEdges n c .A := by
    intro w hadj
    have hadjR : (SimpleGraph.fromRel (cc5LiftRel n)).Adj
        (attemptPoleVertex n c .A t) w := by
      rw [← heq]
      exact hadj
    let hdec : DecidableRel
      (SimpleGraph.fromRel (cc5LiftRel n)).Adj := Classical.decRel _
    have hmemN : w ∈ (SimpleGraph.fromRel (cc5LiftRel n)).neighborFinset
        (⟨c, .A, dTerminalVertex t⟩ : CC5Vertex n) :=
      (SimpleGraph.mem_neighborFinset _ _ _).mpr hadjR
    rw [cc5Lift_neighborFinset_terminal_A n hn c t] at hmemN
    have hOr := Finset.mem_union.mp hmemN
    rcases hOr with himg | hsing
    · have hex : ∃ u', u' ∈ dGraph.neighborFinset (dTerminalVertex t) ∧
          (⟨c, .A, u'⟩ : CC5Vertex n) = w :=
        Finset.mem_image.mp himg
      obtain ⟨u', hu', heqU⟩ := hex
      right
      have hadjD : dGraph.Adj (dTerminalVertex t) u' :=
        (SimpleGraph.mem_neighborFinset _ _ _).mp hu'
      have he0 : s(dTerminalVertex t, u') ∈ dInternalEdges :=
        (dGraph_adj_iff _ _).mp hadjD
      simp only [cc5ColInternalEdges]
      refine Finset.mem_image.mpr ⟨s(dTerminalVertex t, u'), he0, ?_⟩
      simp only [Sym2.map_mk, ← heqU, attemptPoleVertex]
    · left
      exact Finset.mem_singleton.mp hsing
  constructor
  · rintro ⟨e, heM, hpole, hnot'⟩
    obtain ⟨x, y, rfl⟩ := sym2_exists e
    rw [Sym2.mem_iff] at hpole
    have hAdj : (cc5Lift n).Adj x y := by
      have hmem : s(x, y) ∈ (cc5Lift n).edgeSet :=
        SimpleGraph.mem_edgeFinset.mp (M.property.1 heM)
      exact (SimpleGraph.mem_edgeSet _).mp hmem
    rcases hpole with hpx | hpy
    · subst hpx
      rcases hmain y hAdj with hW | hInt
      · have heq2 : s(attemptPoleVertex n c .A t, y)
            = s(attemptPoleVertex n c .A t, cc5ExtA n c t) := by
          rw [hW]
        rw [heq2] at heM
        exact heM
      · exact absurd hInt hnot'
    · subst hpy
      have hAdjS : (cc5Lift n).Adj (attemptPoleVertex n c .A t) x :=
        hAdj.symm
      rcases hmain x hAdjS with hW | hInt
      · have heq2 : s(x, attemptPoleVertex n c .A t)
            = s(attemptPoleVertex n c .A t, cc5ExtA n c t) := by
          rw [hW, Sym2.eq_swap]
        rw [heq2] at heM
        exact heM
      · rw [Sym2.eq_swap] at hInt
        exact absurd hInt hnot'
  · intro hmem
    refine ⟨s(attemptPoleVertex n c .A t, cc5ExtA n c t), hmem, ?_, hnot⟩
    exact Sym2.mem_mk_left _ _

/-- On the `B` side, exposure is boundary-edge membership. -/
theorem pv_exposed_iff_boundary_B (n : Nat) (hn : 2 ≤ n) [NeZero (4 * n)]
    (M : Cubic.Matching.PerfectMatchingEdges (cc5Lift n)) (c : Fin (4 * n)) (t : DTerminal)
    (hnot : s(attemptPoleVertex n c .B t, cc5ExtB n c t) ∉
      cc5ColInternalEdges n c .B) :
    attemptExposed n M c .B t ↔
      s(attemptPoleVertex n c .B t, cc5ExtB n c t) ∈ M.val := by
  have hpos : 0 < 4 * n := by omega
  have heq : cc5Lift n = SimpleGraph.fromRel (cc5LiftRel n) := by
    dsimp [cc5Lift]
    rw [dite_eq_left hpos]
  have hmain : ∀ w : CC5Vertex n,
      (cc5Lift n).Adj (attemptPoleVertex n c .B t) w →
        w = cc5ExtB n c t ∨
          s(attemptPoleVertex n c .B t, w) ∈
            cc5ColInternalEdges n c .B := by
    intro w hadj
    have hadjR : (SimpleGraph.fromRel (cc5LiftRel n)).Adj
        (attemptPoleVertex n c .B t) w := by
      rw [← heq]
      exact hadj
    let hdec : DecidableRel
      (SimpleGraph.fromRel (cc5LiftRel n)).Adj := Classical.decRel _
    have hmemN : w ∈ (SimpleGraph.fromRel (cc5LiftRel n)).neighborFinset
        (⟨c, .B, dTerminalVertex t⟩ : CC5Vertex n) :=
      (SimpleGraph.mem_neighborFinset _ _ _).mpr hadjR
    rw [cc5Lift_neighborFinset_terminal_B n hn c t] at hmemN
    have hOr := Finset.mem_union.mp hmemN
    rcases hOr with himg | hsing
    · have hex : ∃ u', u' ∈ dGraph.neighborFinset (dTerminalVertex t) ∧
          (⟨c, .B, u'⟩ : CC5Vertex n) = w :=
        Finset.mem_image.mp himg
      obtain ⟨u', hu', heqU⟩ := hex
      right
      have hadjD : dGraph.Adj (dTerminalVertex t) u' :=
        (SimpleGraph.mem_neighborFinset _ _ _).mp hu'
      have he0 : s(dTerminalVertex t, u') ∈ dInternalEdges :=
        (dGraph_adj_iff _ _).mp hadjD
      simp only [cc5ColInternalEdges]
      refine Finset.mem_image.mpr ⟨s(dTerminalVertex t, u'), he0, ?_⟩
      simp only [Sym2.map_mk, ← heqU, attemptPoleVertex]
    · left
      exact Finset.mem_singleton.mp hsing
  constructor
  · rintro ⟨e, heM, hpole, hnot'⟩
    obtain ⟨x, y, rfl⟩ := sym2_exists e
    rw [Sym2.mem_iff] at hpole
    have hAdj : (cc5Lift n).Adj x y := by
      have hmem : s(x, y) ∈ (cc5Lift n).edgeSet :=
        SimpleGraph.mem_edgeFinset.mp (M.property.1 heM)
      exact (SimpleGraph.mem_edgeSet _).mp hmem
    rcases hpole with hpx | hpy
    · subst hpx
      rcases hmain y hAdj with hW | hInt
      · have heq2 : s(attemptPoleVertex n c .B t, y)
            = s(attemptPoleVertex n c .B t, cc5ExtB n c t) := by
          rw [hW]
        rw [heq2] at heM
        exact heM
      · exact absurd hInt hnot'
    · subst hpy
      have hAdjS : (cc5Lift n).Adj (attemptPoleVertex n c .B t) x :=
        hAdj.symm
      rcases hmain x hAdjS with hW | hInt
      · have heq2 : s(x, attemptPoleVertex n c .B t)
            = s(attemptPoleVertex n c .B t, cc5ExtB n c t) := by
          rw [hW, Sym2.eq_swap]
        rw [heq2] at heM
        exact heM
      · rw [Sym2.eq_swap] at hInt
        exact absurd hInt hnot'
  · intro hmem
    refine ⟨s(attemptPoleVertex n c .B t, cc5ExtB n c t), hmem, ?_, hnot⟩
    exact Sym2.mem_mk_left _ _

/-! Boundary edges lie outside the internal edge sets in both neighbouring
columns. -/

lemma pv_seamAu_not_internal (n : Nat) (hn : 2 ≤ n) (c : Fin (4 * n)) :
    haveI : NeZero (4 * n) := ⟨by omega⟩
    s((⟨c, .A, dTerminalVertex .u⟩ : CC5Vertex n),
      (⟨cc5Next n c, .B, dTerminalVertex .v⟩ : CC5Vertex n)) ∉
      cc5ColInternalEdges n c .A := by
  have : NeZero (4 * n) := ⟨by omega⟩
  intro h
  rw [cc5ColInternalEdges, Finset.mem_image] at h
  obtain ⟨e0, _, heq⟩ := h
  obtain ⟨x, y, rfl⟩ := sym2_exists e0
  simp only [Sym2.map_mk, Sym2.eq_iff] at heq
  rcases heq with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact cc5Next_ne_self_of_two_le n hn c
      (by simpa using (cc5Col_eq_of_eq h2).symm)
  · exact cc5Next_ne_self_of_two_le n hn c
      (by simpa using (cc5Col_eq_of_eq h1).symm)

lemma pv_seamAv_not_internal (n : Nat) (hn : 2 ≤ n) (c : Fin (4 * n)) :
    haveI : NeZero (4 * n) := ⟨by omega⟩
    s((⟨c, .A, dTerminalVertex .v⟩ : CC5Vertex n),
      (⟨cc5Next n c, .B, dTerminalVertex .x⟩ : CC5Vertex n)) ∉
      cc5ColInternalEdges n c .A := by
  have : NeZero (4 * n) := ⟨by omega⟩
  intro h
  rw [cc5ColInternalEdges, Finset.mem_image] at h
  obtain ⟨e0, _, heq⟩ := h
  obtain ⟨x, y, rfl⟩ := sym2_exists e0
  simp only [Sym2.map_mk, Sym2.eq_iff] at heq
  rcases heq with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact cc5Next_ne_self_of_two_le n hn c
      (by simpa using (cc5Col_eq_of_eq h2).symm)
  · exact cc5Next_ne_self_of_two_le n hn c
      (by simpa using (cc5Col_eq_of_eq h1).symm)

lemma pv_seamBy_not_internal (n : Nat) (hn : 2 ≤ n) (c : Fin (4 * n)) :
    haveI : NeZero (4 * n) := ⟨by omega⟩
    s((⟨c, .B, dTerminalVertex .y⟩ : CC5Vertex n),
      (⟨cc5Next n c, .A, dTerminalVertex .x⟩ : CC5Vertex n)) ∉
      cc5ColInternalEdges n c .B := by
  have : NeZero (4 * n) := ⟨by omega⟩
  intro h
  rw [cc5ColInternalEdges, Finset.mem_image] at h
  obtain ⟨e0, _, heq⟩ := h
  obtain ⟨x, y, rfl⟩ := sym2_exists e0
  simp only [Sym2.map_mk, Sym2.eq_iff] at heq
  rcases heq with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact cc5Next_ne_self_of_two_le n hn c
      (by simpa using (cc5Col_eq_of_eq h2).symm)
  · exact cc5Next_ne_self_of_two_le n hn c
      (by simpa using (cc5Col_eq_of_eq h1).symm)

lemma pv_seamBu_not_internal (n : Nat) (hn : 2 ≤ n) (c : Fin (4 * n)) :
    haveI : NeZero (4 * n) := ⟨by omega⟩
    s((⟨c, .B, dTerminalVertex .u⟩ : CC5Vertex n),
      (⟨cc5Next n c, .A, dTerminalVertex .y⟩ : CC5Vertex n)) ∉
      cc5ColInternalEdges n c .B := by
  have : NeZero (4 * n) := ⟨by omega⟩
  intro h
  rw [cc5ColInternalEdges, Finset.mem_image] at h
  obtain ⟨e0, _, heq⟩ := h
  obtain ⟨x, y, rfl⟩ := sym2_exists e0
  simp only [Sym2.map_mk, Sym2.eq_iff] at heq
  rcases heq with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact cc5Next_ne_self_of_two_le n hn c
      (by simpa using (cc5Col_eq_of_eq h2).symm)
  · exact cc5Next_ne_self_of_two_le n hn c
      (by simpa using (cc5Col_eq_of_eq h1).symm)

lemma pv_seamAx_prev_not_internal (n : Nat) (hn : 2 ≤ n) (c : Fin (4 * n)) :
    haveI : NeZero (4 * n) := ⟨by omega⟩
    s((⟨c, .A, dTerminalVertex .x⟩ : CC5Vertex n),
      (⟨cc5Prev n c, .B, dTerminalVertex .y⟩ : CC5Vertex n)) ∉
      cc5ColInternalEdges n c .A := by
  have : NeZero (4 * n) := ⟨by omega⟩
  intro h
  rw [cc5ColInternalEdges, Finset.mem_image] at h
  obtain ⟨e0, _, heq⟩ := h
  obtain ⟨x, y, rfl⟩ := sym2_exists e0
  simp only [Sym2.map_mk, Sym2.eq_iff] at heq
  rcases heq with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact cc5Prev_ne_self n hn c (cc5Col_eq_of_eq h2).symm
  · exact cc5Prev_ne_self n hn c (cc5Col_eq_of_eq h1).symm

lemma pv_seamAy_prev_not_internal (n : Nat) (hn : 2 ≤ n) (c : Fin (4 * n)) :
    haveI : NeZero (4 * n) := ⟨by omega⟩
    s((⟨c, .A, dTerminalVertex .y⟩ : CC5Vertex n),
      (⟨cc5Prev n c, .B, dTerminalVertex .u⟩ : CC5Vertex n)) ∉
      cc5ColInternalEdges n c .A := by
  have : NeZero (4 * n) := ⟨by omega⟩
  intro h
  rw [cc5ColInternalEdges, Finset.mem_image] at h
  obtain ⟨e0, _, heq⟩ := h
  obtain ⟨x, y, rfl⟩ := sym2_exists e0
  simp only [Sym2.map_mk, Sym2.eq_iff] at heq
  rcases heq with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact cc5Prev_ne_self n hn c (cc5Col_eq_of_eq h2).symm
  · exact cc5Prev_ne_self n hn c (cc5Col_eq_of_eq h1).symm

lemma pv_seamBv_prev_not_internal (n : Nat) (hn : 2 ≤ n) (c : Fin (4 * n)) :
    haveI : NeZero (4 * n) := ⟨by omega⟩
    s((⟨c, .B, dTerminalVertex .v⟩ : CC5Vertex n),
      (⟨cc5Prev n c, .A, dTerminalVertex .u⟩ : CC5Vertex n)) ∉
      cc5ColInternalEdges n c .B := by
  have : NeZero (4 * n) := ⟨by omega⟩
  intro h
  rw [cc5ColInternalEdges, Finset.mem_image] at h
  obtain ⟨e0, _, heq⟩ := h
  obtain ⟨x, y, rfl⟩ := sym2_exists e0
  simp only [Sym2.map_mk, Sym2.eq_iff] at heq
  rcases heq with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact cc5Prev_ne_self n hn c (cc5Col_eq_of_eq h2).symm
  · exact cc5Prev_ne_self n hn c (cc5Col_eq_of_eq h1).symm

lemma pv_seamBx_prev_not_internal (n : Nat) (hn : 2 ≤ n) (c : Fin (4 * n)) :
    haveI : NeZero (4 * n) := ⟨by omega⟩
    s((⟨c, .B, dTerminalVertex .x⟩ : CC5Vertex n),
      (⟨cc5Prev n c, .A, dTerminalVertex .v⟩ : CC5Vertex n)) ∉
      cc5ColInternalEdges n c .B := by
  have : NeZero (4 * n) := ⟨by omega⟩
  intro h
  rw [cc5ColInternalEdges, Finset.mem_image] at h
  obtain ⟨e0, _, heq⟩ := h
  obtain ⟨x, y, rfl⟩ := sym2_exists e0
  simp only [Sym2.map_mk, Sym2.eq_iff] at heq
  rcases heq with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact cc5Prev_ne_self n hn c (cc5Col_eq_of_eq h2).symm
  · exact cc5Prev_ne_self n hn c (cc5Col_eq_of_eq h1).symm

/-! Seam agreement: the two endpoints of a seam edge share their exposed
status. These are the prop-level chaining identities (gap R3 core). -/

/-- Seam `A_c.u -- B_{next}.v`: shared exposed status. -/
theorem pv_seamAu_agree (n : Nat) (hn : 2 ≤ n)
    (M : Cubic.Matching.PerfectMatchingEdges (cc5Lift n)) (c : Fin (4 * n)) :
    haveI : NeZero (4 * n) := ⟨by omega⟩
    attemptExposed n M c .A .u ↔
      attemptExposed n M (cc5Next n c) .B .v := by
  have : NeZero (4 * n) := ⟨by omega⟩
  rw [pv_exposed_iff_boundary_A n hn M c .u
      (pv_seamAu_not_internal n hn c),
    pv_exposed_iff_boundary_B n hn M (cc5Next n c) .v
      (pv_seamBv_prev_not_internal n hn (cc5Next n c))]
  have eA : cc5ExtA n c .u
      = (⟨cc5Next n c, .B, dTerminalVertex .v⟩ : CC5Vertex n) := rfl
  have eB : cc5ExtB n (cc5Next n c) .v
      = (⟨c, .A, dTerminalVertex .u⟩ : CC5Vertex n) := by
    have hcc : cc5Prev n (cc5Next n c) = c := cc5Prev_next n hn c
    show (⟨cc5Prev n (cc5Next n c), .A, dTerminalVertex .u⟩ : CC5Vertex n)
      = _
    rw [hcc]
  have eP : attemptPoleVertex n c .A .u
      = (⟨c, .A, dTerminalVertex .u⟩ : CC5Vertex n) := rfl
  have eQ : attemptPoleVertex n (cc5Next n c) .B .v
      = (⟨cc5Next n c, .B, dTerminalVertex .v⟩ : CC5Vertex n) := rfl
  have heq : s(attemptPoleVertex n c .A .u, cc5ExtA n c .u)
      = s(attemptPoleVertex n (cc5Next n c) .B .v,
        cc5ExtB n (cc5Next n c) .v) := by
    rw [eP, eA, eQ, eB, Sym2.eq_swap]
  rw [heq]

/-- Seam `A_c.v -- B_{next}.x`: shared exposed status. -/
theorem pv_seamAv_agree (n : Nat) (hn : 2 ≤ n)
    (M : Cubic.Matching.PerfectMatchingEdges (cc5Lift n)) (c : Fin (4 * n)) :
    haveI : NeZero (4 * n) := ⟨by omega⟩
    attemptExposed n M c .A .v ↔
      attemptExposed n M (cc5Next n c) .B .x := by
  have : NeZero (4 * n) := ⟨by omega⟩
  rw [pv_exposed_iff_boundary_A n hn M c .v
      (pv_seamAv_not_internal n hn c),
    pv_exposed_iff_boundary_B n hn M (cc5Next n c) .x
      (pv_seamBx_prev_not_internal n hn (cc5Next n c))]
  have eA : cc5ExtA n c .v
      = (⟨cc5Next n c, .B, dTerminalVertex .x⟩ : CC5Vertex n) := rfl
  have eB : cc5ExtB n (cc5Next n c) .x
      = (⟨c, .A, dTerminalVertex .v⟩ : CC5Vertex n) := by
    have hcc : cc5Prev n (cc5Next n c) = c := cc5Prev_next n hn c
    show (⟨cc5Prev n (cc5Next n c), .A, dTerminalVertex .v⟩ : CC5Vertex n)
      = _
    rw [hcc]
  have eP : attemptPoleVertex n c .A .v
      = (⟨c, .A, dTerminalVertex .v⟩ : CC5Vertex n) := rfl
  have eQ : attemptPoleVertex n (cc5Next n c) .B .x
      = (⟨cc5Next n c, .B, dTerminalVertex .x⟩ : CC5Vertex n) := rfl
  have heq : s(attemptPoleVertex n c .A .v, cc5ExtA n c .v)
      = s(attemptPoleVertex n (cc5Next n c) .B .x,
        cc5ExtB n (cc5Next n c) .x) := by
    rw [eP, eA, eQ, eB, Sym2.eq_swap]
  rw [heq]

/-- Seam `B_c.y -- A_{next}.x`: shared exposed status. -/
theorem pv_seamBy_agree (n : Nat) (hn : 2 ≤ n)
    (M : Cubic.Matching.PerfectMatchingEdges (cc5Lift n)) (c : Fin (4 * n)) :
    haveI : NeZero (4 * n) := ⟨by omega⟩
    attemptExposed n M c .B .y ↔
      attemptExposed n M (cc5Next n c) .A .x := by
  have : NeZero (4 * n) := ⟨by omega⟩
  rw [pv_exposed_iff_boundary_B n hn M c .y
      (pv_seamBy_not_internal n hn c),
    pv_exposed_iff_boundary_A n hn M (cc5Next n c) .x
      (pv_seamAx_prev_not_internal n hn (cc5Next n c))]
  have eB : cc5ExtB n c .y
      = (⟨cc5Next n c, .A, dTerminalVertex .x⟩ : CC5Vertex n) := rfl
  have eA : cc5ExtA n (cc5Next n c) .x
      = (⟨c, .B, dTerminalVertex .y⟩ : CC5Vertex n) := by
    have hcc : cc5Prev n (cc5Next n c) = c := cc5Prev_next n hn c
    show (⟨cc5Prev n (cc5Next n c), .B, dTerminalVertex .y⟩ : CC5Vertex n)
      = _
    rw [hcc]
  have eP : attemptPoleVertex n c .B .y
      = (⟨c, .B, dTerminalVertex .y⟩ : CC5Vertex n) := rfl
  have eQ : attemptPoleVertex n (cc5Next n c) .A .x
      = (⟨cc5Next n c, .A, dTerminalVertex .x⟩ : CC5Vertex n) := rfl
  have heq : s(attemptPoleVertex n c .B .y, cc5ExtB n c .y)
      = s(attemptPoleVertex n (cc5Next n c) .A .x,
        cc5ExtA n (cc5Next n c) .x) := by
    rw [eP, eB, eQ, eA, Sym2.eq_swap]
  rw [heq]

/-- Seam `B_c.u -- A_{next}.y`: shared exposed status. -/
theorem pv_seamBu_agree (n : Nat) (hn : 2 ≤ n)
    (M : Cubic.Matching.PerfectMatchingEdges (cc5Lift n)) (c : Fin (4 * n)) :
    haveI : NeZero (4 * n) := ⟨by omega⟩
    attemptExposed n M c .B .u ↔
      attemptExposed n M (cc5Next n c) .A .y := by
  have : NeZero (4 * n) := ⟨by omega⟩
  rw [pv_exposed_iff_boundary_B n hn M c .u
      (pv_seamBu_not_internal n hn c),
    pv_exposed_iff_boundary_A n hn M (cc5Next n c) .y
      (pv_seamAy_prev_not_internal n hn (cc5Next n c))]
  have eB : cc5ExtB n c .u
      = (⟨cc5Next n c, .A, dTerminalVertex .y⟩ : CC5Vertex n) := rfl
  have eA : cc5ExtA n (cc5Next n c) .y
      = (⟨c, .B, dTerminalVertex .u⟩ : CC5Vertex n) := by
    have hcc : cc5Prev n (cc5Next n c) = c := cc5Prev_next n hn c
    show (⟨cc5Prev n (cc5Next n c), .B, dTerminalVertex .u⟩ : CC5Vertex n)
      = _
    rw [hcc]
  have eP : attemptPoleVertex n c .B .u
      = (⟨c, .B, dTerminalVertex .u⟩ : CC5Vertex n) := rfl
  have eQ : attemptPoleVertex n (cc5Next n c) .A .y
      = (⟨cc5Next n c, .A, dTerminalVertex .y⟩ : CC5Vertex n) := rfl
  have heq : s(attemptPoleVertex n c .B .u, cc5ExtB n c .u)
      = s(attemptPoleVertex n (cc5Next n c) .A .y,
        cc5ExtA n (cc5Next n c) .y) := by
    rw [eP, eB, eQ, eA, Sym2.eq_swap]
  rw [heq]

end SnarkBounds
