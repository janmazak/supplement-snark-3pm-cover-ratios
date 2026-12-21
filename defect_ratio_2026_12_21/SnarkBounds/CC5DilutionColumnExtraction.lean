module

public import SnarkBounds.CC5DilutionPoleSideA
public import SnarkBounds.CC5DilutionPoleSideB
public import Cubic.Matching.External.Edmonds
public import SnarkBounds.CC5MatchingCertificateReflection
public import SnarkBounds.CC5PoleValid

@[expose] public section


namespace SnarkBounds

open Finset SimpleGraph

/-! # D5L-02A3: side-A exposure agreement + validity (CC5 dilution)

Merges the helper chains of `D5L-02A1` (side-A nonterminal degree) and
`D5L-02A2` (side-A terminal degree), keeping one copy of each duplicate
helper, and combines them with canonical `d5lAMaskBit_proved` and
`d5lAGlobalValid_proved` to give an assumption-free side-A validity
theorem. Strategy (i) from the handoff.
-/

/-- Active-kind adjacency transport (both directions), side-A copy. -/
theorem d5lAActiveAdj_proved (k : CC5DilutionKind) (hk : k = .active)
    (a b : DVertexCC5) :
    (cc5DilutionLocalGraph k).Adj (cc5DilutionActiveCast hk a)
      (cc5DilutionActiveCast hk b) ↔ dGraph.Adj a b := by
  cases hk
  rfl

/-- Every side-A certificate row lies in the internal side image. -/
theorem d5lAEdge_mem_internal_proved (x y t : Nat)
    (c : Fin (cc5DilutionColumnCount x y t))
    (hk : cc5DilutionWord x y t c = .active) (k : Fin 35) :
    d5lAEdge_proved x y t c hk k ∈ cc5D5LInternalSide_proved x y t c .A := by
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
  have himg := cc5D5LInternalSide_mem_proved x y t c .A _ _ hmem
  have heq : d5lAEdge_proved x y t c hk k =
      s(cc5D5LLocalEmb_proved x y t c .A (cc5DilutionActiveCast hk a),
        cc5D5LLocalEmb_proved x y t c .A (cc5DilutionActiveCast hk b)) := by
    simp [d5lAEdge_proved, hfun, cc5D5LLocalEmb_proved,
      d5lAEmb_proved]
  rw [heq]
  exact himg

/-- An internal side-A matching edge incident to an embedded vertex comes
from a unique certificate row. -/
theorem d5lARow_of_internal_incident_proved (x y t : Nat)
    (c : Fin (cc5DilutionColumnCount x y t))
    (hk : cc5DilutionWord x y t c = .active)
    (vv : DVertexCC5) (e : Sym2 (CC5DilutionVertex x y t))
    (heI : e ∈ cc5D5LInternalSide_proved x y t c .A)
    (hv : d5lAEmb_proved x y t c hk vv ∈ e) :
    ∃ k : Fin 35, d5lAEdge_proved x y t c hk k = e ∧
      d5lAEmb_proved x y t c hk vv ∈ d5lAEdge_proved x y t c hk k := by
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
    exact ((d5lAActiveAdj_proved _ hk aa bb).mp h)
  have hmemD : s(aa, bb) ∈ dInternalEdges := (dGraph_adj_iff aa bb).mp hadjD
  have himg : s(aa, bb) ∈ (Finset.univ : Finset (Fin 35)).image certEdgeFun := by
    rw [certEdgeFun_image_eq]
    exact hmemD
  obtain ⟨k, _, hkEq⟩ := Finset.mem_image.mp himg
  refine ⟨k, ?_, ?_⟩
  · have heA : d5lAEdge_proved x y t c hk k =
        s((⟨c, .A, a0⟩ : CC5DilutionVertex x y t),
          (⟨c, .A, b0⟩ : CC5DilutionVertex x y t)) := by
      simp only [d5lAEdge_proved, hkEq, Sym2.map_mk, d5lAEmb_proved,
        haa, hbb]
    have hmap : Sym2.map (cc5D5LLocalEmb_proved x y t c .A) s(a0, b0) =
        s((⟨c, .A, a0⟩ : CC5DilutionVertex x y t),
          (⟨c, .A, b0⟩ : CC5DilutionVertex x y t)) := by
      simp [cc5D5LLocalEmb_proved]
    rw [heA, hmap]
  · have heA : d5lAEdge_proved x y t c hk k =
        s((⟨c, .A, a0⟩ : CC5DilutionVertex x y t),
          (⟨c, .A, b0⟩ : CC5DilutionVertex x y t)) := by
      simp only [d5lAEdge_proved, hkEq, Sym2.map_mk, d5lAEmb_proved,
        haa, hbb]
    rw [heA]
    have hmap : Sym2.map (cc5D5LLocalEmb_proved x y t c .A) s(a0, b0) =
        s((⟨c, .A, a0⟩ : CC5DilutionVertex x y t),
          (⟨c, .A, b0⟩ : CC5DilutionVertex x y t)) := by
      simp [cc5D5LLocalEmb_proved]
    rw [hmap] at hv
    exact hv

/-- One-row increment of the side-A degree loop, mirroring
`vertexDegreeInMatching`. -/
def d5lAIncr_proved (v : Fin 25) (bits : UInt64) (a : Nat) : Nat :=
  if (((bits >>> a.toUInt64) &&& (1 : UInt64)) != 0) = true then
    match certEdgePairs[a]? with
    | some (p1, p2) => if (v.val == p1 || v.val == p2) = true then 1 else 0
    | none => 0
  else 0

/-- The executable degree loop equals the `d5lAIncr_proved` sum
(side-A copy of `pv_loop_eq`). -/
theorem d5lALoop_eq_proved (v : Fin 25) (bits : UInt64) (d s : Nat)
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
      = b + ∑ i ∈ Finset.Ico s 35, d5lAIncr_proved v bits i := by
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
    have hsplit : ∑ i ∈ Finset.Ico s 35, d5lAIncr_proved v bits i
        = d5lAIncr_proved v bits s + ∑ i ∈ Finset.Ico (s + 1) 35, d5lAIncr_proved v bits i := by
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
        have hincr : d5lAIncr_proved v bits s = 0 := by
          simp only [d5lAIncr_proved, ite_eq_left ht, hget]
        rw [hsplit, hincr, ih (s + 1) (by omega) _ (Nat.mod_one _) (Nat.zero_le _)]
        ac_rfl
      | some p =>
        obtain ⟨p1, p2⟩ := p
        dsimp only
        by_cases hi : ((v.val == p1 || v.val == p2) = true)
        · rw [ite_eq_left hi]
          simp only [pure_bind]
          have hincr : d5lAIncr_proved v bits s = 1 := by
            simp only [d5lAIncr_proved, ite_eq_left ht, hget, ite_eq_left hi]
          rw [hsplit, hincr, ih (s + 1) (by omega) _ (Nat.mod_one _) (Nat.zero_le _)]
          ac_rfl
        · rw [ite_eq_right hi]
          simp only [pure_bind]
          have hincr : d5lAIncr_proved v bits s = 0 := by
            simp only [d5lAIncr_proved, ite_eq_left ht, hget, ite_eq_right hi]
          rw [hsplit, hincr, ih (s + 1) (by omega) _ (Nat.mod_one _) (Nat.zero_le _)]
          ac_rfl
    · rw [ite_eq_right ht]
      simp only [pure_bind]
      have hincr : d5lAIncr_proved v bits s = 0 := by
        simp only [d5lAIncr_proved, ite_eq_right ht]
      rw [hsplit, hincr, ih (s + 1) (by omega) _ (Nat.mod_one _) (Nat.zero_le _)]
      ac_rfl

/-- The executable `vertexDegreeInMatching` equals the side-A incr sum. -/
theorem d5lADeg_eq_sum_proved (v : Fin 25) (x y t : Nat)
    (M : Cubic.Matching.PerfectMatchingEdges (cc5DilutionGraph x y t))
    (c : Fin (cc5DilutionColumnCount x y t))
    (hk : cc5DilutionWord x y t c = .active) :
    vertexDegreeInMatching v (d5lABits_proved x y t M c hk) =
      ∑ i ∈ Finset.range 35, d5lAIncr_proved v (d5lABits_proved x y t M c hk) i := by
  have h := d5lALoop_eq_proved v (d5lABits_proved x y t M c hk) 35 0 (by omega) 0
    (Nat.mod_one _) (Nat.zero_le _)
  rw [Nat.Ico_zero_eq_range, Nat.zero_add] at h
  simp only [vertexDegreeInMatching, Std.Legacy.Range.forIn_eq_forIn_range',
    bind_pure] at h ⊢
  exact h

/-- Side-A row incidence: the `(==)` test at the certificate pair of `k`
holds iff the embedded vertex lies in the row edge. -/
theorem d5lATouchesMem_proved (x y t : Nat)
    (c : Fin (cc5DilutionColumnCount x y t))
    (hk : cc5DilutionWord x y t c = .active) (k : Fin 35) (v : Fin 25)
    (a b : Nat) (ha : a < 25) (hb : b < 25)
    (hget : certEdgePairs[k.val]? = some (a, b)) :
    (((v.val == a || v.val == b)) = true) ↔
      (d5lAEmb_proved x y t c hk v ∈ d5lAEdge_proved x y t c hk k) := by
  have hfun := pv_certEdgeFun_eq k.val k.isLt a b hget
  have heq : (⟨k.val, k.isLt⟩ : Fin 35) = k := Fin.ext rfl
  rw [heq] at hfun
  have hcastA : (Fin.ofNat 25 a).val = a := by
    change a % 25 = a
    exact Nat.mod_eq_of_lt ha
  have hcastB : (Fin.ofNat 25 b).val = b := by
    change b % 25 = b
    exact Nat.mod_eq_of_lt hb
  simp only [d5lAEdge_proved, hfun, Sym2.map_mk, Sym2.mem_iff]
  constructor
  · intro h
    rw [Bool.or_eq_true, beq_iff_eq, beq_iff_eq] at h
    rcases h with h | h
    · left
      have hveq : v = Fin.ofNat 25 a := by
        rw [Fin.ext_iff, hcastA]
        exact h
      exact congrArg (d5lAEmb_proved x y t c hk) hveq
    · right
      have hveq : v = Fin.ofNat 25 b := by
        rw [Fin.ext_iff, hcastB]
        exact h
      exact congrArg (d5lAEmb_proved x y t c hk) hveq
  · rintro (h | h)
    · rw [Bool.or_eq_true]
      left
      have hinj := d5lAEmb_injective_proved x y t c hk h
      rw [Fin.ext_iff, hcastA] at hinj
      exact beq_iff_eq.mpr hinj
    · rw [Bool.or_eq_true]
      right
      have hinj := d5lAEmb_injective_proved x y t c hk h
      rw [Fin.ext_iff, hcastB] at hinj
      exact beq_iff_eq.mpr hinj

/-- `UInt64.ofNat` preserves `testBit` below `2 ^ 64` (side-A copy). -/
theorem d5lAOfNat_tb_proved (m k : Nat) (hk : k < 64) :
    ((UInt64.ofNat m).toNat.testBit k = true) ↔ (m.testBit k = true) := by
  rw [UInt64.toNat_ofNat', Nat.testBit_mod_two_pow]
  simp [hk]

/-- Side-A row test in `!= 0` form: bit `k` of the word is set iff row `k`
is selected (`certEdgePairs` order). Reuses `pv_uint64_test_iff` and the
canonical `d5lANat_testBit_proved`. -/
theorem d5lARow_ne0_proved (x y t : Nat)
    (M : Cubic.Matching.PerfectMatchingEdges (cc5DilutionGraph x y t))
    (c : Fin (cc5DilutionColumnCount x y t))
    (hk : cc5DilutionWord x y t c = .active) (k : Fin 35) :
    (((((d5lABits_proved x y t M c hk >>> k.val.toUInt64) &&& (1 : UInt64))) != 0) =
      true) ↔
      (d5lASel_proved x y t M c hk k = true) := by
  have hk64 : k.val < 64 := by omega
  rw [pv_uint64_test_iff _ k.val hk64, d5lABits_proved,
    d5lAOfNat_tb_proved _ _ hk64, d5lANat_testBit_proved]
  constructor
  · rintro ⟨k', h1, h2⟩
    have heq : k' = k := Fin.ext h2
    rw [heq] at h1
    exact h1
  · intro h
    exact ⟨k, h, rfl⟩

/-- Selected side-A rows at `v`: rows whose internal edge lies in `M` and
touches the embedded vertex. -/
def d5lASelAt_proved (x y t : Nat)
    (M : Cubic.Matching.PerfectMatchingEdges (cc5DilutionGraph x y t))
    (c : Fin (cc5DilutionColumnCount x y t))
    (hk : cc5DilutionWord x y t c = .active) (v : Fin 25) :
    Finset (Fin 35) :=
  Finset.univ.filter (fun k =>
    d5lASel_proved x y t M c hk k = true ∧
      d5lAEmb_proved x y t c hk v ∈ d5lAEdge_proved x y t c hk k)

/-- One incr step equals the row-membership indicator. -/
theorem d5lAIncr_eq_proved (x y t : Nat)
    (M : Cubic.Matching.PerfectMatchingEdges (cc5DilutionGraph x y t))
    (c : Fin (cc5DilutionColumnCount x y t))
    (hk : cc5DilutionWord x y t c = .active) (v : Fin 25) (k : Fin 35) :
    d5lAIncr_proved v (d5lABits_proved x y t M c hk) k.val =
      (if (d5lASel_proved x y t M c hk k = true ∧
        d5lAEmb_proved x y t c hk v ∈ d5lAEdge_proved x y t c hk k) then 1 else 0) := by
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
  have hab := d5lACertVals_lt_proved (a, b) hmem
  have htest : ((((d5lABits_proved x y t M c hk >>> k.val.toUInt64) &&&
      (1 : UInt64)) != 0)) = d5lASel_proved x y t M c hk k := by
    have h := d5lARow_ne0_proved x y t M c hk k
    cases ht : (((d5lABits_proved x y t M c hk >>> k.val.toUInt64) &&&
      (1 : UInt64)) != 0) <;> cases hP : d5lASel_proved x y t M c hk k <;> simp_all
  have hmemA : ((v.val == a || v.val == b)) =
      decide (d5lAEmb_proved x y t c hk v ∈ d5lAEdge_proved x y t c hk k) := by
    have h1 : ((v.val == a || v.val == b) = true) ↔
        (d5lAEmb_proved x y t c hk v ∈ d5lAEdge_proved x y t c hk k) :=
      d5lATouchesMem_proved x y t c hk k v a b hab.1 hab.2 hget
    cases hi : (v.val == a || v.val == b) with
    | true =>
      have hm : d5lAEmb_proved x y t c hk v ∈ d5lAEdge_proved x y t c hk k :=
        h1.mp hi
      exact (decide_eq_true hm).symm
    | false =>
      have hm : ¬ d5lAEmb_proved x y t c hk v ∈ d5lAEdge_proved x y t c hk k := by
        intro hmcon
        exact absurd (h1.mpr hmcon) (by rw [hi]; decide)
      exact (decide_eq_false hm).symm
  simp only [d5lAIncr_proved, htest, hget, hmemA]
  by_cases hP : (d5lASel_proved x y t M c hk k) = true <;>
    by_cases hQ : (decide (d5lAEmb_proved x y t c hk v ∈
      d5lAEdge_proved x y t c hk k)) = true <;>
    simp_all

/-- The incr sum counts the selected incident rows. -/
theorem d5lASum_eq_card_proved (x y t : Nat)
    (M : Cubic.Matching.PerfectMatchingEdges (cc5DilutionGraph x y t))
    (c : Fin (cc5DilutionColumnCount x y t))
    (hk : cc5DilutionWord x y t c = .active) (v : Fin 25) :
    ∑ i ∈ Finset.range 35, d5lAIncr_proved v (d5lABits_proved x y t M c hk) i =
      (d5lASelAt_proved x y t M c hk v).card := by
  have hper : ∀ k : Fin 35, d5lAIncr_proved v (d5lABits_proved x y t M c hk) k.val =
      (if (d5lASel_proved x y t M c hk k = true ∧
        d5lAEmb_proved x y t c hk v ∈ d5lAEdge_proved x y t c hk k) then 1 else 0) :=
    fun k => d5lAIncr_eq_proved x y t M c hk v k
  rw [Finset.sum_range]
  trans ∑ k : Fin 35, (if (d5lASel_proved x y t M c hk k = true ∧
    d5lAEmb_proved x y t c hk v ∈ d5lAEdge_proved x y t c hk k) then 1 else 0)
  · exact Finset.sum_congr rfl (fun k _ => hper k)
  · rw [← Finset.card_filter]
    have himg : (Finset.univ.filter (fun k : Fin 35 =>
        (d5lASel_proved x y t M c hk k = true ∧
          d5lAEmb_proved x y t c hk v ∈ d5lAEdge_proved x y t c hk k))) =
        d5lASelAt_proved x y t M c hk v := rfl
    rw [himg]

/-- Selected side-A rows lie in `M`. -/
theorem d5lASel_sub_proved (x y t : Nat)
    (M : Cubic.Matching.PerfectMatchingEdges (cc5DilutionGraph x y t))
    (c : Fin (cc5DilutionColumnCount x y t))
    (hk : cc5DilutionWord x y t c = .active) (k : Fin 35)
    (h : d5lASel_proved x y t M c hk k = true) :
    d5lAEdge_proved x y t c hk k ∈ M.val :=
  of_decide_eq_true h

/-- A nonterminal side-A vertex selects exactly one row: the unique global
matching edge at the embedded vertex is internal (via
`d5lInternal_edge_internal_proved`), hence a certificate row, and perfect
uniqueness forces `card = 1`. -/
theorem d5lASelAt_nonterminal_single_proved (x y t : Nat)
    (hx : 0 < x) (ht : 0 < t)
    (M : Cubic.Matching.PerfectMatchingEdges (cc5DilutionGraph x y t))
    (c : Fin (cc5DilutionColumnCount x y t))
    (hk : cc5DilutionWord x y t c = .active) (v : Fin 25)
    (hv : ∀ s : DTerminal, v ≠ dTerminalVertex s) :
    (d5lASelAt_proved x y t M c hk v).card = 1 := by
  have hterm : ∀ s : DTerminal,
      cc5DilutionActiveCast hk v ≠ cc5DilutionTerminal (cc5DilutionWord x y t c) s := by
    intro s hs
    have hcast := cc5DilutionActiveCast_terminal (k := cc5DilutionWord x y t c) hk s
    exact hv s (cc5DilutionActiveCast_injective hk (hs.trans hcast.symm))
  have hcard := M.property.2 (d5lAEmb_proved x y t c hk v)
  rw [Finset.card_eq_one] at hcard
  obtain ⟨eStar, heStar⟩ := hcard
  have hmemStar : eStar ∈ M.val.filter
      (fun e => d5lAEmb_proved x y t c hk v ∈ e) := by
    rw [heStar]
    exact Finset.mem_singleton_self eStar
  have heMStar := (Finset.mem_filter.mp hmemStar).1
  have hvStar := (Finset.mem_filter.mp hmemStar).2
  have heIStar : eStar ∈ cc5D5LInternalSide_proved x y t c .A := by
    have hloc : (⟨c, .A, cc5DilutionActiveCast hk v⟩ :
        CC5DilutionVertex x y t) = d5lAEmb_proved x y t c hk v := rfl
    rw [← hloc] at hvStar
    exact d5lInternal_edge_internal_proved x y t hx ht M c .A
      (cc5DilutionActiveCast hk v) hterm eStar heMStar hvStar
  obtain ⟨kStar, hkEq, hkMemStar⟩ :=
    d5lARow_of_internal_incident_proved x y t c hk v eStar heIStar hvStar
  have hSelStar : d5lASel_proved x y t M c hk kStar = true := by
    simp only [d5lASel_proved]
    rw [hkEq]
    exact decide_eq_true heMStar
  have hmemAt : kStar ∈ d5lASelAt_proved x y t M c hk v := by
    simp only [d5lASelAt_proved, Finset.mem_filter, Finset.mem_univ,
      true_and]
    exact ⟨hSelStar, hkMemStar⟩
  rw [Finset.card_eq_one]
  refine ⟨kStar, ?_⟩
  ext k
  simp only [Finset.mem_singleton]
  constructor
  · intro hkMem2
    simp only [d5lASelAt_proved, Finset.mem_filter, Finset.mem_univ,
      true_and] at hkMem2
    obtain ⟨hSel2, hmem2⟩ := hkMem2
    have heM2 := d5lASel_sub_proved x y t M c hk k hSel2
    have heq : d5lAEdge_proved x y t c hk k = eStar := by
      have hfil : d5lAEdge_proved x y t c hk k ∈ M.val.filter
          (fun e => d5lAEmb_proved x y t c hk v ∈ e) :=
        Finset.mem_filter.mpr ⟨heM2, hmem2⟩
      rw [heStar] at hfil
      exact Finset.mem_singleton.mp hfil
    exact d5lAEdge_injective_proved x y t c hk (heq.trans hkEq.symm)
  · intro hkk
    rw [hkk]
    exact hmemAt

/-- Main D5L-02A1 result: every nonterminal pole vertex has internal
matching degree one in `d5lABits_proved`. -/
theorem d5lANontermDeg_proved (x y t : Nat)
    (hx : 0 < x) (ht : 0 < t)
    (M : Cubic.Matching.PerfectMatchingEdges (cc5DilutionGraph x y t))
    (c : Fin (cc5DilutionColumnCount x y t))
    (hk : cc5DilutionWord x y t c = .active) (v : Fin 25)
    (hv : ∀ s : DTerminal, v ≠ dTerminalVertex s) :
    vertexDegreeInMatching v (d5lABits_proved x y t M c hk) = 1 := by
  rw [d5lADeg_eq_sum_proved v x y t M c hk,
    d5lASum_eq_card_proved x y t M c hk v]
  exact d5lASelAt_nonterminal_single_proved x y t hx ht M c hk v hv

/-! ## D5L-02A2 uniques (terminal side) -/

/-- Side-A terminal vertex equals the side-A embedding of the `D` terminal. -/
theorem d5lATermV_eq_proved (x y t : Nat)
    (c : Fin (cc5DilutionColumnCount x y t))
    (hk : cc5DilutionWord x y t c = .active) (s : DTerminal) :
    d5lTermV_proved x y t c .A s = d5lAEmb_proved x y t c hk (dTerminalVertex s) := by
  simp [d5lTermV_proved, d5lAEmb_proved,
    ← cc5DilutionActiveCast_terminal hk s]

/-- An exposed side-A terminal selects no row. -/
theorem d5lASelAt_exposed_empty_proved (x y t : Nat)
    [NeZero (cc5DilutionColumnCount x y t)]
    (hx : 0 < x) (ht : 0 < t)
    (M : Cubic.Matching.PerfectMatchingEdges (cc5DilutionGraph x y t))
    (c : Fin (cc5DilutionColumnCount x y t))
    (hk : cc5DilutionWord x y t c = .active) (s : DTerminal)
    (hexp : d5lExtEdge_proved x y t c .A s ∈ M.val) :
    d5lASelAt_proved x y t M c hk (dTerminalVertex s) = ∅ := by
  rw [Finset.eq_empty_iff_forall_notMem]
  intro k hkMem
  simp only [d5lASelAt_proved, Finset.mem_filter, Finset.mem_univ,
    true_and] at hkMem
  obtain ⟨hSel, hmem⟩ := hkMem
  have heM := d5lASel_sub_proved x y t M c hk k hSel
  have heI := d5lAEdge_mem_internal_proved x y t c hk k
  have hv : d5lTermV_proved x y t c .A s ∈ d5lAEdge_proved x y t c hk k := by
    rw [d5lATermV_eq_proved x y t c hk s]
    exact hmem
  exact d5lTerminal_exposed_no_internal_proved x y t hx ht M c .A s hexp _ heI hv heM

/-- An unexposed side-A terminal selects exactly one row. -/
theorem d5lASelAt_unexposed_single_proved (x y t : Nat)
    [NeZero (cc5DilutionColumnCount x y t)]
    (hx : 0 < x) (ht : 0 < t)
    (M : Cubic.Matching.PerfectMatchingEdges (cc5DilutionGraph x y t))
    (c : Fin (cc5DilutionColumnCount x y t))
    (hk : cc5DilutionWord x y t c = .active) (s : DTerminal)
    (hunexp : d5lExtEdge_proved x y t c .A s ∉ M.val) :
    (d5lASelAt_proved x y t M c hk (dTerminalVertex s)).card = 1 := by
  obtain ⟨e, heM, heI, hve⟩ :=
    d5lTerminal_unexposed_has_internal_proved x y t hx ht M c .A s hunexp
  have hveB : d5lAEmb_proved x y t c hk (dTerminalVertex s) ∈ e := by
    rw [← d5lATermV_eq_proved x y t c hk s]
    exact hve
  obtain ⟨kStar, hkEq, hkMem⟩ :=
    d5lARow_of_internal_incident_proved x y t c hk _ e heI hveB
  have hSelStar : d5lASel_proved x y t M c hk kStar = true := by
    simp only [d5lASel_proved]
    rw [hkEq]
    exact decide_eq_true heM
  have hmemStar : kStar ∈ d5lASelAt_proved x y t M c hk (dTerminalVertex s) := by
    simp only [d5lASelAt_proved, Finset.mem_filter, Finset.mem_univ,
      true_and]
    exact ⟨hSelStar, hkMem⟩
  rw [Finset.card_eq_one]
  refine ⟨kStar, ?_⟩
  ext k
  simp only [Finset.mem_singleton]
  constructor
  · intro hkMem2
    simp only [d5lASelAt_proved, Finset.mem_filter, Finset.mem_univ,
      true_and] at hkMem2
    obtain ⟨hSel2, hmem2⟩ := hkMem2
    have heM2 := d5lASel_sub_proved x y t M c hk k hSel2
    have hv2 : d5lTermV_proved x y t c .A s ∈ d5lAEdge_proved x y t c hk k := by
      rw [d5lATermV_eq_proved x y t c hk s]
      exact hmem2
    have hvStar : d5lTermV_proved x y t c .A s ∈ e := hve
    have heq : d5lAEdge_proved x y t c hk k = e := by
      apply d5lTerminal_unique_edge_proved x y t M c .A s _ _ ⟨heM2, hv2⟩
        ⟨heM, hvStar⟩
    have hinj := d5lAEdge_injective_proved x y t c hk (heq.trans hkEq.symm)
    exact hinj
  · intro hkk
    rw [hkk]
    exact hmemStar

/-- Side-A terminal degree: internal degree is zero exactly when the
external edge belongs to the global matching, and one otherwise. -/
theorem d5lATermDeg_proved (x y t : Nat) [NeZero (cc5DilutionColumnCount x y t)]
    (hx : 0 < x) (ht : 0 < t)
    (M : Cubic.Matching.PerfectMatchingEdges (cc5DilutionGraph x y t))
    (c : Fin (cc5DilutionColumnCount x y t))
    (hk : cc5DilutionWord x y t c = .active) (s : DTerminal) :
    vertexDegreeInMatching (dTerminalVertex s) (d5lABits_proved x y t M c hk) =
      (if decide (d5lExtEdge_proved x y t c .A s ∈ M.val) then 0 else 1) := by
  have hdeg : vertexDegreeInMatching (dTerminalVertex s)
      (d5lABits_proved x y t M c hk) =
      (d5lASelAt_proved x y t M c hk (dTerminalVertex s)).card := by
    rw [d5lADeg_eq_sum_proved _ x y t M c hk,
      d5lASum_eq_card_proved x y t M c hk]
  by_cases hexp : d5lExtEdge_proved x y t c .A s ∈ M.val
  · have hcard : (d5lASelAt_proved x y t M c hk (dTerminalVertex s)).card = 0 := by
      rw [d5lASelAt_exposed_empty_proved x y t hx ht M c hk s hexp]
      rfl
    rw [hdeg, hcard, ite_eq_left (decide_eq_true hexp)]
  · have hcard : (d5lASelAt_proved x y t M c hk (dTerminalVertex s)).card = 1 :=
      d5lASelAt_unexposed_single_proved x y t hx ht M c hk s hexp
    have hcond : decide (d5lExtEdge_proved x y t c .A s ∈ M.val) = false :=
      decide_eq_false hexp
    rw [hdeg, hcard, ite_eq_right (by simp [hcond])]

/-! ## D5L-02A3 main result: assumption-free side-A validity -/

/-- Assumption-free side-A pole validity: the canonical side-A word and
mask of one global perfect matching at one active column satisfy exact
pole incidence. Exposure agreement is canonical `d5lAMaskBit_proved`. -/
theorem d5lASide_valid_proved (x y t : Nat)
    [NeZero (cc5DilutionColumnCount x y t)]
    (hx : 0 < x) (ht : 0 < t)
    (M : Cubic.Matching.PerfectMatchingEdges (cc5DilutionGraph x y t))
    (c : Fin (cc5DilutionColumnCount x y t))
    (hk : cc5DilutionWord x y t c = .active) :
    isDPoleMatchingValid (d5lABits_proved x y t M c hk)
      (d5lAMask_proved x y t M c) = true :=
  d5lAGlobalValid_proved x y t hx ht M c hk
    (fun s => d5lAMaskBit_proved x y t M c s)
    (fun s => d5lATermDeg_proved x y t hx ht M c hk s)
    (fun v hv => d5lANontermDeg_proved x y t hx ht M c hk v hv)





/-! ## D5L-03A: row extraction (CC5 dilution)

Apply `CC5MatchingReadback.c5c_uint_valid_exact_extract` to the assumption-free
side-A theorem `d5lASide_valid_proved` (above) and the canonical
`d5lBSide_valid_proved`. Side conditions `>>> 35 = 0` / `>>> 5 = 0`
are proved from the bit/word constructions.
-/

/-- Side-A word is below `2 ^ 35`. -/
theorem d5lANat_lt35_proved (x y t : Nat)
    (M : Cubic.Matching.PerfectMatchingEdges (cc5DilutionGraph x y t))
    (c : Fin (cc5DilutionColumnCount x y t))
    (hk : cc5DilutionWord x y t c = .active) :
    d5lANat_proved x y t M c hk < 2 ^ 35 := by
  have hPow : ∀ k : Fin 35, (2 ^ k.val : Nat) < 2 ^ 35 :=
    fun k => Nat.pow_lt_pow_right (by norm_num) k.isLt
  have hStep : ∀ (acc : Nat), acc < 2 ^ 35 → ∀ k : Fin 35,
      (if d5lASel_proved x y t M c hk k then acc ||| 2 ^ k.val else acc) <
        2 ^ 35 := by
    intro acc hacc k
    by_cases h : d5lASel_proved x y t M c hk k = true
    · rw [ite_eq_left h]
      exact Nat.or_lt_two_pow hacc (hPow k)
    · rw [ite_eq_right h]
      exact hacc
  have hFold : ∀ (l : List (Fin 35)) (acc : Nat), acc < 2 ^ 35 →
      (l.foldl (fun acc k =>
        if d5lASel_proved x y t M c hk k then acc ||| 2 ^ k.val else acc)
        acc) < 2 ^ 35 := by
    intro l
    induction l with
    | nil =>
      intro acc hacc
      rw [List.foldl_nil]
      exact hacc
    | cons hd tl ih =>
      intro acc hacc
      rw [List.foldl_cons]
      exact ih _ (hStep acc hacc hd)
  unfold d5lANat_proved
  exact hFold (List.finRange 35) 0 (by norm_num)

/-- Side-A bits have no high bits above 35. -/
theorem d5lABits_high_proved (x y t : Nat)
    (M : Cubic.Matching.PerfectMatchingEdges (cc5DilutionGraph x y t))
    (c : Fin (cc5DilutionColumnCount x y t))
    (hk : cc5DilutionWord x y t c = .active) :
    d5lABits_proved x y t M c hk >>> 35 = 0 := by
  have hNat := d5lANat_lt35_proved x y t M c hk
  have hNat64 : d5lANat_proved x y t M c hk < 2 ^ 64 := by
    calc d5lANat_proved x y t M c hk < 2 ^ 35 := hNat
      _ ≤ 2 ^ 64 := Nat.pow_le_pow_right (by norm_num) (by norm_num)
  apply UInt64.toNat_inj.mp
  rw [UInt64.toNat_shiftRight]
  have h35 : (35 : UInt64).toNat = 35 := by decide
  rw [h35]
  have hMod64 : 35 % 64 = 35 := by decide
  rw [hMod64]
  have hBits : (d5lABits_proved x y t M c hk).toNat =
      d5lANat_proved x y t M c hk := by
    unfold d5lABits_proved
    rw [pv_ofNat_toNat, Nat.mod_eq_of_lt hNat64]
  rw [hBits, Nat.shiftRight_eq_div_pow]
  have hZero : (0 : UInt64).toNat = 0 := by decide
  rw [hZero]
  exact Nat.div_eq_of_lt hNat

/-- Side-A mask has no high bits above 5. -/
theorem d5lAMask_high_proved (x y t : Nat)
    [NeZero (cc5DilutionColumnCount x y t)]
    (M : Cubic.Matching.PerfectMatchingEdges (cc5DilutionGraph x y t))
    (c : Fin (cc5DilutionColumnCount x y t)) :
    d5lAMask_proved x y t M c >>> 5 = 0 := by
  unfold d5lAMask_proved
  generalize decide (d5lExtEdge_proved x y t c .A .u ∈ M.val) = au
  generalize decide (d5lExtEdge_proved x y t c .A .v ∈ M.val) = av
  generalize decide (d5lExtEdge_proved x y t c .A .w ∈ M.val) = aw
  generalize decide (d5lExtEdge_proved x y t c .A .x ∈ M.val) = ax
  generalize decide (d5lExtEdge_proved x y t c .A .y ∈ M.val) = ay
  cases au <;> cases av <;> cases aw <;> cases ax <;> cases ay <;> decide

/-- Side-B word is below `2 ^ 35`. -/
theorem d5lBNat_lt35_proved (x y t : Nat)
    (M : Cubic.Matching.PerfectMatchingEdges (cc5DilutionGraph x y t))
    (c : Fin (cc5DilutionColumnCount x y t))
    (hk : cc5DilutionWord x y t c = .active) :
    d5lBNat_proved x y t M c hk < 2 ^ 35 := by
  have hPow : ∀ k : Fin 35, (2 ^ k.val : Nat) < 2 ^ 35 :=
    fun k => Nat.pow_lt_pow_right (by norm_num) k.isLt
  have hStep : ∀ (acc : Nat), acc < 2 ^ 35 → ∀ k : Fin 35,
      (if d5lBSel_proved x y t M c hk k then acc ||| 2 ^ k.val else acc) <
        2 ^ 35 := by
    intro acc hacc k
    by_cases h : d5lBSel_proved x y t M c hk k = true
    · rw [ite_eq_left h]
      exact Nat.or_lt_two_pow hacc (hPow k)
    · rw [ite_eq_right h]
      exact hacc
  have hFold : ∀ (l : List (Fin 35)) (acc : Nat), acc < 2 ^ 35 →
      (l.foldl (fun acc k =>
        if d5lBSel_proved x y t M c hk k then acc ||| 2 ^ k.val else acc)
        acc) < 2 ^ 35 := by
    intro l
    induction l with
    | nil =>
      intro acc hacc
      rw [List.foldl_nil]
      exact hacc
    | cons hd tl ih =>
      intro acc hacc
      rw [List.foldl_cons]
      exact ih _ (hStep acc hacc hd)
  unfold d5lBNat_proved
  exact hFold (List.finRange 35) 0 (by norm_num)

/-- Side-B bits have no high bits above 35. -/
theorem d5lBBits_high_proved (x y t : Nat)
    (M : Cubic.Matching.PerfectMatchingEdges (cc5DilutionGraph x y t))
    (c : Fin (cc5DilutionColumnCount x y t))
    (hk : cc5DilutionWord x y t c = .active) :
    d5lBBits_proved x y t M c hk >>> 35 = 0 := by
  have hNat := d5lBNat_lt35_proved x y t M c hk
  have hNat64 : d5lBNat_proved x y t M c hk < 2 ^ 64 := by
    calc d5lBNat_proved x y t M c hk < 2 ^ 35 := hNat
      _ ≤ 2 ^ 64 := Nat.pow_le_pow_right (by norm_num) (by norm_num)
  apply UInt64.toNat_inj.mp
  rw [UInt64.toNat_shiftRight]
  have h35 : (35 : UInt64).toNat = 35 := by decide
  rw [h35]
  have hMod64 : 35 % 64 = 35 := by decide
  rw [hMod64]
  have hBits : (d5lBBits_proved x y t M c hk).toNat =
      d5lBNat_proved x y t M c hk := by
    unfold d5lBBits_proved
    rw [pv_ofNat_toNat, Nat.mod_eq_of_lt hNat64]
  rw [hBits, Nat.shiftRight_eq_div_pow]
  have hZero : (0 : UInt64).toNat = 0 := by decide
  rw [hZero]
  exact Nat.div_eq_of_lt hNat

/-- Side-B mask has no high bits above 5. -/
theorem d5lBMask_high_proved (x y t : Nat)
    [NeZero (cc5DilutionColumnCount x y t)]
    (M : Cubic.Matching.PerfectMatchingEdges (cc5DilutionGraph x y t))
    (c : Fin (cc5DilutionColumnCount x y t)) :
    d5lBMask_proved x y t M c >>> 5 = 0 := by
  unfold d5lBMask_proved
  generalize decide (d5lExtEdge_proved x y t c .B .u ∈ M.val) = bu
  generalize decide (d5lExtEdge_proved x y t c .B .v ∈ M.val) = bv
  generalize decide (d5lExtEdge_proved x y t c .B .w ∈ M.val) = bw
  generalize decide (d5lExtEdge_proved x y t c .B .x ∈ M.val) = bx
  generalize decide (d5lExtEdge_proved x y t c .B .y ∈ M.val) = by_
  cases bu <;> cases bv <;> cases bw <;> cases bx <;> cases by_ <;> decide

/-- Side-A row extraction: the semantic side-A word/mask occur exactly
in the 146-row certificate table. -/
theorem d5lARow_extract_proved (x y t : Nat)
    [NeZero (cc5DilutionColumnCount x y t)]
    (hx : 0 < x) (ht : 0 < t)
    (M : Cubic.Matching.PerfectMatchingEdges (cc5DilutionGraph x y t))
    (c : Fin (cc5DilutionColumnCount x y t))
    (hk : cc5DilutionWord x y t c = .active) :
    ∃ i : Fin 146,
      certMatchingEdgeBits.getD i.val 0 = d5lABits_proved x y t M c hk ∧
        certMatchingMasks.getD i.val 0 = d5lAMask_proved x y t M c :=
  CC5MatchingReadback.c5c_uint_valid_exact_extract _ _
    (d5lABits_high_proved x y t M c hk)
    (d5lAMask_high_proved x y t M c)
    (d5lASide_valid_proved x y t hx ht M c hk)

/-- Side-B row extraction: the semantic side-B word/mask occur exactly
in the 146-row certificate table. -/
theorem d5lBRow_extract_proved (x y t : Nat)
    [NeZero (cc5DilutionColumnCount x y t)]
    (hx : 0 < x) (ht : 0 < t)
    (M : Cubic.Matching.PerfectMatchingEdges (cc5DilutionGraph x y t))
    (c : Fin (cc5DilutionColumnCount x y t))
    (hk : cc5DilutionWord x y t c = .active) :
    ∃ i : Fin 146,
      certMatchingEdgeBits.getD i.val 0 = d5lBBits_proved x y t M c hk ∧
        certMatchingMasks.getD i.val 0 = d5lBMask_proved x y t M c :=
  CC5MatchingReadback.c5c_uint_valid_exact_extract _ _
    (d5lBBits_high_proved x y t M c hk)
    (d5lBMask_high_proved x y t M c)
    (d5lBSide_valid_proved x y t hx ht M c hk)

/-- Combined row extraction for D5L-03B: row indices `iA iB : Fin 146`
with exact table equalities for side A (bits, mask) then side B
(bits, mask), in that order. -/
theorem d5lRows_extract_proved (x y t : Nat)
    [NeZero (cc5DilutionColumnCount x y t)]
    (hx : 0 < x) (ht : 0 < t)
    (M : Cubic.Matching.PerfectMatchingEdges (cc5DilutionGraph x y t))
    (c : Fin (cc5DilutionColumnCount x y t))
    (hk : cc5DilutionWord x y t c = .active) :
    ∃ iA iB : Fin 146,
      (certMatchingEdgeBits.getD iA.val 0 = d5lABits_proved x y t M c hk ∧
        certMatchingMasks.getD iA.val 0 = d5lAMask_proved x y t M c) ∧
      (certMatchingEdgeBits.getD iB.val 0 = d5lBBits_proved x y t M c hk ∧
        certMatchingMasks.getD iB.val 0 = d5lBMask_proved x y t M c) := by
  obtain ⟨iA, hA⟩ := d5lARow_extract_proved x y t hx ht M c hk
  obtain ⟨iB, hB⟩ := d5lBRow_extract_proved x y t hx ht M c hk
  exact ⟨iA, iB, hA, hB⟩











/-! ## D5L-03B: row exposure agreement (CC5 dilution)

Rewrite every selected row mask bit to actual global external-edge
membership, for all five terminals. The row equalities from
`d5lRows_extract_proved` identify the table masks with the semantic
masks `d5lAMask_proved` / `d5lBMask_proved`; the canonical
`d5lAMaskBit_proved` / `d5lBMaskBit_proved` then read each bit back as
membership of `d5lExtEdge_proved` in `M`. The combined theorem returns
row indices together with table equalities and full `∀ s` agreement, so
D5L-04 can build `d5lSingleState_proved` with no `agreeA`/`agreeB`
hypotheses.
-/

/-- Side-A row mask agreement: every bit of the selected table row equals
global external-edge membership, for all five terminals. -/
theorem d5lARow_maskAgree_proved (x y t : Nat)
    [NeZero (cc5DilutionColumnCount x y t)]
    (M : Cubic.Matching.PerfectMatchingEdges (cc5DilutionGraph x y t))
    (c : Fin (cc5DilutionColumnCount x y t))
    (iA : Fin 146)
    (hMask : certMatchingMasks.getD iA.val 0 = d5lAMask_proved x y t M c) :
    ∀ s : DTerminal, d5lMaskBit_proved (certMatchingMasks.getD iA.val 0) s =
      decide (d5lExtEdge_proved x y t c .A s ∈ M.val) := by
  intro s
  rw [hMask]
  exact d5lAMaskBit_proved x y t M c s

/-- Side-B row mask agreement: every bit of the selected table row equals
global external-edge membership, for all five terminals. -/
theorem d5lBRow_maskAgree_proved (x y t : Nat)
    [NeZero (cc5DilutionColumnCount x y t)]
    (M : Cubic.Matching.PerfectMatchingEdges (cc5DilutionGraph x y t))
    (c : Fin (cc5DilutionColumnCount x y t))
    (iB : Fin 146)
    (hMask : certMatchingMasks.getD iB.val 0 = d5lBMask_proved x y t M c) :
    ∀ s : DTerminal, d5lMaskBit_proved (certMatchingMasks.getD iB.val 0) s =
      decide (d5lExtEdge_proved x y t c .B s ∈ M.val) := by
  intro s
  rw [hMask]
  exact d5lBMaskBit_proved x y t M c s

/-- Closed five-terminal table for side A, for D5L-04 convenience. -/
theorem d5lARow_maskAgree5_proved (x y t : Nat)
    [NeZero (cc5DilutionColumnCount x y t)]
    (M : Cubic.Matching.PerfectMatchingEdges (cc5DilutionGraph x y t))
    (c : Fin (cc5DilutionColumnCount x y t))
    (iA : Fin 146)
    (hMask : certMatchingMasks.getD iA.val 0 = d5lAMask_proved x y t M c) :
    d5lMaskBit_proved (certMatchingMasks.getD iA.val 0) .u =
        decide (d5lExtEdge_proved x y t c .A .u ∈ M.val) ∧
      d5lMaskBit_proved (certMatchingMasks.getD iA.val 0) .v =
        decide (d5lExtEdge_proved x y t c .A .v ∈ M.val) ∧
      d5lMaskBit_proved (certMatchingMasks.getD iA.val 0) .w =
        decide (d5lExtEdge_proved x y t c .A .w ∈ M.val) ∧
      d5lMaskBit_proved (certMatchingMasks.getD iA.val 0) .x =
        decide (d5lExtEdge_proved x y t c .A .x ∈ M.val) ∧
      d5lMaskBit_proved (certMatchingMasks.getD iA.val 0) .y =
        decide (d5lExtEdge_proved x y t c .A .y ∈ M.val) := by
  have h := d5lARow_maskAgree_proved x y t M c iA hMask
  exact ⟨h .u, h .v, h .w, h .x, h .y⟩

/-- Closed five-terminal table for side B, for D5L-04 convenience. -/
theorem d5lBRow_maskAgree5_proved (x y t : Nat)
    [NeZero (cc5DilutionColumnCount x y t)]
    (M : Cubic.Matching.PerfectMatchingEdges (cc5DilutionGraph x y t))
    (c : Fin (cc5DilutionColumnCount x y t))
    (iB : Fin 146)
    (hMask : certMatchingMasks.getD iB.val 0 = d5lBMask_proved x y t M c) :
    d5lMaskBit_proved (certMatchingMasks.getD iB.val 0) .u =
        decide (d5lExtEdge_proved x y t c .B .u ∈ M.val) ∧
      d5lMaskBit_proved (certMatchingMasks.getD iB.val 0) .v =
        decide (d5lExtEdge_proved x y t c .B .v ∈ M.val) ∧
      d5lMaskBit_proved (certMatchingMasks.getD iB.val 0) .w =
        decide (d5lExtEdge_proved x y t c .B .w ∈ M.val) ∧
      d5lMaskBit_proved (certMatchingMasks.getD iB.val 0) .x =
        decide (d5lExtEdge_proved x y t c .B .x ∈ M.val) ∧
      d5lMaskBit_proved (certMatchingMasks.getD iB.val 0) .y =
        decide (d5lExtEdge_proved x y t c .B .y ∈ M.val) := by
  have h := d5lBRow_maskAgree_proved x y t M c iB hMask
  exact ⟨h .u, h .v, h .w, h .x, h .y⟩

/-- Combined no-assumption row extraction with mask agreement: row indices
with exact table equalities for side A then side B, plus full `∀ s`
exposure agreement on both rows. D5L-04 feeds `agreeA`/`agreeB` directly
into `d5lSingleState_masks_mem_proved`, `d5lSingleState_rung_proved`, and
`d5lSingleState_adm_proved` to build `d5lSingleState_proved` with no
extra hypotheses. -/
theorem d5lRows_maskAgree_proved (x y t : Nat)
    [NeZero (cc5DilutionColumnCount x y t)]
    (hx : 0 < x) (ht : 0 < t)
    (M : Cubic.Matching.PerfectMatchingEdges (cc5DilutionGraph x y t))
    (c : Fin (cc5DilutionColumnCount x y t))
    (hk : cc5DilutionWord x y t c = .active) :
    ∃ iA iB : Fin 146,
      (certMatchingEdgeBits.getD iA.val 0 = d5lABits_proved x y t M c hk ∧
        certMatchingMasks.getD iA.val 0 = d5lAMask_proved x y t M c) ∧
      (certMatchingEdgeBits.getD iB.val 0 = d5lBBits_proved x y t M c hk ∧
        certMatchingMasks.getD iB.val 0 = d5lBMask_proved x y t M c) ∧
      (∀ s : DTerminal, d5lMaskBit_proved (certMatchingMasks.getD iA.val 0) s =
        decide (d5lExtEdge_proved x y t c .A s ∈ M.val)) ∧
      (∀ s : DTerminal, d5lMaskBit_proved (certMatchingMasks.getD iB.val 0) s =
        decide (d5lExtEdge_proved x y t c .B s ∈ M.val)) := by
  obtain ⟨iA, iB, hA, hB⟩ := d5lRows_extract_proved x y t hx ht M c hk
  refine ⟨iA, iB, hA, hB, ?_, ?_⟩
  · exact d5lARow_maskAgree_proved x y t M c iA hA.2
  · exact d5lBRow_maskAgree_proved x y t M c iB hB.2







/-! ## D5L-04: no-assumption single state (CC5 dilution)

Dependency: D5L-03B (`d5lRows_maskAgree_proved` above). From one global
perfect matching `M` and one active column `c` -- with no `agreeA`/`agreeB`
hypotheses -- build the canonical single-matching state
`d5lSingleState_proved x y t M c ia ib` (defined in
`SnarkBounds.CC5DilutionMatchingState`) and prove its admissibility, mask
membership, and exact pole incidence. The name `d5lSingleState_proved` is
already taken by the canonical state constructor, so the no-assumption
wrappers below end in `_noAgree_proved` / `_proj_proved`.
-/

/-- No-assumption single state: from one matching and one active column,
extract row indices with exact table equalities, full exposure agreement,
admissibility of the canonical single state, mask-list membership, and
exact pole incidence on both sides. -/
theorem d5lSingleState_noAgree_proved (x y t : Nat)
    [NeZero (cc5DilutionColumnCount x y t)]
    (hx : 0 < x) (ht : 0 < t)
    (M : Cubic.Matching.PerfectMatchingEdges (cc5DilutionGraph x y t))
    (c : Fin (cc5DilutionColumnCount x y t))
    (hk : cc5DilutionWord x y t c = .active) :
    ∃ ia ib : Fin 146,
      (certMatchingEdgeBits.getD ia.val 0 = d5lABits_proved x y t M c hk ∧
        certMatchingMasks.getD ia.val 0 = d5lAMask_proved x y t M c) ∧
      (certMatchingEdgeBits.getD ib.val 0 = d5lBBits_proved x y t M c hk ∧
        certMatchingMasks.getD ib.val 0 = d5lBMask_proved x y t M c) ∧
      (∀ s : DTerminal, d5lMaskBit_proved (certMatchingMasks.getD ia.val 0) s =
        decide (d5lExtEdge_proved x y t c .A s ∈ M.val)) ∧
      (∀ s : DTerminal, d5lMaskBit_proved (certMatchingMasks.getD ib.val 0) s =
        decide (d5lExtEdge_proved x y t c .B s ∈ M.val)) ∧
      d5lSingleAdm_proved (d5lSingleState_proved x y t M c ia ib) = true ∧
      (certMatchingMasks.getD ia.val 0,
        certMatchingMasks.getD ib.val 0) ∈ d5lSingleMasks_proved ∧
      isDPoleMatchingValid
        (d5lSingleAEdgeBits_proved (d5lSingleState_proved x y t M c ia ib))
        (d5lSingleAMask_proved (d5lSingleState_proved x y t M c ia ib)) = true ∧
      isDPoleMatchingValid
        (d5lSingleBEdgeBits_proved (d5lSingleState_proved x y t M c ia ib))
        (d5lSingleBMask_proved (d5lSingleState_proved x y t M c ia ib)) = true := by
  obtain ⟨ia, ib, hA, hB, agreeA, agreeB⟩ :=
    d5lRows_maskAgree_proved x y t hx ht M c hk
  have hadm := d5lSingleState_adm_proved x y t M c ia ib agreeA agreeB
  have hmem := d5lSingleState_masks_mem_proved x y t M c ia ib agreeA agreeB
  have hinc := d5lSingleState_incidence_proved x y t M c ia ib
  exact ⟨ia, ib, hA, hB, agreeA, agreeB, hadm, hmem, hinc.1, hinc.2⟩

/-- State-level projection for D5L-05: an admissible canonical single state
whose recorded masks and edge rows coincide with the semantic words. -/
theorem d5lSingleStateOf_proj_proved (x y t : Nat)
    [NeZero (cc5DilutionColumnCount x y t)]
    (hx : 0 < x) (ht : 0 < t)
    (M : Cubic.Matching.PerfectMatchingEdges (cc5DilutionGraph x y t))
    (c : Fin (cc5DilutionColumnCount x y t))
    (hk : cc5DilutionWord x y t c = .active) :
    ∃ s : D5LSingle_proved,
      d5lSingleAdm_proved s = true ∧
      d5lSingleAMask_proved s = d5lAMask_proved x y t M c ∧
      d5lSingleBMask_proved s = d5lBMask_proved x y t M c ∧
      d5lSingleAEdgeBits_proved s = d5lABits_proved x y t M c hk ∧
      d5lSingleBEdgeBits_proved s = d5lBBits_proved x y t M c hk := by
  obtain ⟨ia, ib, hA, hB, _, _, hadm, _, _, _⟩ :=
    d5lSingleState_noAgree_proved x y t hx ht M c hk
  exact ⟨d5lSingleState_proved x y t M c ia ib, hadm, hA.2, hB.2, hA.1, hB.1⟩




/-! ## D5L-05: three-matching column state (CC5 dilution)

Dependency: D5L-04 (`d5lSingleState_noAgree_proved` above). From three global
perfect matchings `M0 M1 M2` at one active column `c`, build three admissible
canonical single states, form the finite column triple
`d5lTripleColMasks_proved`, prove `d5lColAdm_proved = true`, dominate the
finite charge `d5lColCharge_proved` by the exact row-union counts (canonical
`d5lInternalExact_ge_lower_proved`, `d5lRungCoincide_proved`,
`d5lLaneCoincide_proved`), and bound the exact rung part by the actual charged
uncovered edges at `c`.

Scope note: the internal profile parts are bounded here by the exact finite
counts `d5lExactInternal_proved`. Reducing those exact counts further to the
cardinal of actual global uncovered edges needs a dilution-side
bit-word-to-Finset correspondence (selected-index sets together with a
`popcount64`-as-card lemma); the canonical analogue exists only for the lift
(`c5fBitsIdx` / `pvSelSet` / `c5gThree_row_union_card` in
`SnarkBounds.CC5InternalCost`). That correspondence, and the per-lane bit identities
for the outgoing-lane part, are left for D5L-07.
-/

/-- Finite charge domination: the lower column charge is bounded by the exact
internal row-union counts plus the exact rung and outgoing-lane counts. The
internal parts use `d5lInternalExact_ge_lower_proved`; rung and lane coincide
by construction (`d5lRungCoincide_proved`, `d5lLaneCoincide_proved`). -/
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

/-- Exact rung count is bounded by the actual charged uncovered edges at `c`:
if some matching covers the rung the exact count is zero; otherwise the rung
itself is one uncovered charged edge. -/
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

/-- Main D5L-05 result: three global perfect matchings at one active column
yield three admissible single states whose finite column triple is admissible,
projects to the semantic masks and edge words, dominates the finite charge by
the exact counts, and whose exact rung part is bounded by the actual charged
uncovered edges at `c`. -/
theorem d5lThreeCol_extract_proved (x y t : Nat)
    [NeZero (cc5DilutionColumnCount x y t)]
    (hx : 0 < x) (ht : 0 < t)
    (M0 M1 M2 : Cubic.Matching.PerfectMatchingEdges (cc5DilutionGraph x y t))
    (c : Fin (cc5DilutionColumnCount x y t))
    (hk : cc5DilutionWord x y t c = .active) :
    ∃ s0 s1 s2 : D5LSingle_proved, ∃ T : D5LColMasks_proved,
      T = d5lTripleColMasks_proved s0 s1 s2 ∧
      d5lSingleAdm_proved s0 = true ∧
      d5lSingleAdm_proved s1 = true ∧
      d5lSingleAdm_proved s2 = true ∧
      d5lTripleCompat_proved s0 s1 s2 = true ∧
      d5lColAdm_proved T = true ∧
      T.a0 = d5lAMask_proved x y t M0 c ∧
      T.a1 = d5lAMask_proved x y t M1 c ∧
      T.a2 = d5lAMask_proved x y t M2 c ∧
      T.b0 = d5lBMask_proved x y t M0 c ∧
      T.b1 = d5lBMask_proved x y t M1 c ∧
      T.b2 = d5lBMask_proved x y t M2 c ∧
      d5lSingleAEdgeBits_proved s0 = d5lABits_proved x y t M0 c hk ∧
      d5lSingleAEdgeBits_proved s1 = d5lABits_proved x y t M1 c hk ∧
      d5lSingleAEdgeBits_proved s2 = d5lABits_proved x y t M2 c hk ∧
      d5lSingleBEdgeBits_proved s0 = d5lBBits_proved x y t M0 c hk ∧
      d5lSingleBEdgeBits_proved s1 = d5lBBits_proved x y t M1 c hk ∧
      d5lSingleBEdgeBits_proved s2 = d5lBBits_proved x y t M2 c hk ∧
      d5lColCharge_proved T ≤
        d5lExactInternal_proved (d5lABits_proved x y t M0 c hk)
          (d5lABits_proved x y t M1 c hk) (d5lABits_proved x y t M2 c hk) +
        (d5lExactInternal_proved (d5lBBits_proved x y t M0 c hk)
            (d5lBBits_proved x y t M1 c hk)
            (d5lBBits_proved x y t M2 c hk) +
        (d5lExactRung_proved (d5lWBit_proved T.a0) (d5lWBit_proved T.a1)
            (d5lWBit_proved T.a2) +
          connectorCost ((outputLane4 T.a0 T.b0).toNat +
            16 * (outputLane4 T.a1 T.b1).toNat +
            256 * (outputLane4 T.a2 T.b2).toNat).toUInt32)) ∧
      d5lExactRung_proved (d5lWBit_proved T.a0) (d5lWBit_proved T.a1)
          (d5lWBit_proved T.a2) ≤
        ((cc5D5LChargedCol_proved x y t c) \
          (M0.val ∪ M1.val ∪ M2.val)).card := by
  obtain ⟨ia0, ib0, hA0, hB0, agreeA0, agreeB0, hadm0, _, _, _⟩ :=
    d5lSingleState_noAgree_proved x y t hx ht M0 c hk
  obtain ⟨ia1, ib1, hA1, hB1, agreeA1, agreeB1, hadm1, _, _, _⟩ :=
    d5lSingleState_noAgree_proved x y t hx ht M1 c hk
  obtain ⟨ia2, ib2, hA2, hB2, agreeA2, agreeB2, hadm2, _, _, _⟩ :=
    d5lSingleState_noAgree_proved x y t hx ht M2 c hk
  set s0 := d5lSingleState_proved x y t M0 c ia0 ib0 with hs0
  set s1 := d5lSingleState_proved x y t M1 c ia1 ib1 with hs1
  set s2 := d5lSingleState_proved x y t M2 c ia2 ib2 with hs2
  set T := d5lTripleColMasks_proved s0 s1 s2 with hT
  have hadm0' : d5lSingleAdm_proved s0 = true := hadm0
  have hadm1' : d5lSingleAdm_proved s1 = true := hadm1
  have hadm2' : d5lSingleAdm_proved s2 = true := hadm2
  have mA0 : T.a0 = certMatchingMasks.getD ia0.val 0 := by
    simp only [hT, hs0, d5lTripleColMasks_proved, d5lSingleAMask_proved,
      d5lSingleState_proved]
  have mA1 : T.a1 = certMatchingMasks.getD ia1.val 0 := by
    simp only [hT, hs1, d5lTripleColMasks_proved, d5lSingleAMask_proved,
      d5lSingleState_proved]
  have mA2 : T.a2 = certMatchingMasks.getD ia2.val 0 := by
    simp only [hT, hs2, d5lTripleColMasks_proved, d5lSingleAMask_proved,
      d5lSingleState_proved]
  have mB0 : T.b0 = certMatchingMasks.getD ib0.val 0 := by
    simp only [hT, hs0, d5lTripleColMasks_proved, d5lSingleBMask_proved,
      d5lSingleState_proved]
  have mB1 : T.b1 = certMatchingMasks.getD ib1.val 0 := by
    simp only [hT, hs1, d5lTripleColMasks_proved, d5lSingleBMask_proved,
      d5lSingleState_proved]
  have mB2 : T.b2 = certMatchingMasks.getD ib2.val 0 := by
    simp only [hT, hs2, d5lTripleColMasks_proved, d5lSingleBMask_proved,
      d5lSingleState_proved]
  have eA0 : d5lSingleAEdgeBits_proved s0 =
      certMatchingEdgeBits.getD ia0.val 0 := by
    simp only [hs0, d5lSingleAEdgeBits_proved, d5lSingleState_proved]
  have eA1 : d5lSingleAEdgeBits_proved s1 =
      certMatchingEdgeBits.getD ia1.val 0 := by
    simp only [hs1, d5lSingleAEdgeBits_proved, d5lSingleState_proved]
  have eA2 : d5lSingleAEdgeBits_proved s2 =
      certMatchingEdgeBits.getD ia2.val 0 := by
    simp only [hs2, d5lSingleAEdgeBits_proved, d5lSingleState_proved]
  have eB0 : d5lSingleBEdgeBits_proved s0 =
      certMatchingEdgeBits.getD ib0.val 0 := by
    simp only [hs0, d5lSingleBEdgeBits_proved, d5lSingleState_proved]
  have eB1 : d5lSingleBEdgeBits_proved s1 =
      certMatchingEdgeBits.getD ib1.val 0 := by
    simp only [hs1, d5lSingleBEdgeBits_proved, d5lSingleState_proved]
  have eB2 : d5lSingleBEdgeBits_proved s2 =
      certMatchingEdgeBits.getD ib2.val 0 := by
    simp only [hs2, d5lSingleBEdgeBits_proved, d5lSingleState_proved]
  refine ⟨s0, s1, s2, T, rfl, hadm0', hadm1', hadm2', ?_, ?_, ?_, ?_, ?_,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp only [d5lTripleCompat_proved, hadm0', hadm1', hadm2', Bool.true_and]
  · have w0 := (d5lSingleState_rung_proved x y t M0 c ia0 ib0
      agreeA0 agreeB0).1
    have w1 := (d5lSingleState_rung_proved x y t M1 c ia1 ib1
      agreeA1 agreeB1).1
    have w2 := (d5lSingleState_rung_proved x y t M2 c ia2 ib2
      agreeA2 agreeB2).1
    rw [d5lColAdm_proved, decide_eq_true_eq]
    refine ⟨by rw [mA0]; exact d5lTableMask_mem_proved ia0,
      by rw [mA1]; exact d5lTableMask_mem_proved ia1,
      by rw [mA2]; exact d5lTableMask_mem_proved ia2,
      by rw [mB0]; exact d5lTableMask_mem_proved ib0,
      by rw [mB1]; exact d5lTableMask_mem_proved ib1,
      by rw [mB2]; exact d5lTableMask_mem_proved ib2, ?_, ?_, ?_⟩
    · rw [mA0, mB0]; exact w0
    · rw [mA1, mB1]; exact w1
    · rw [mA2, mB2]; exact w2
  · rw [mA0]; exact hA0.2
  · rw [mA1]; exact hA1.2
  · rw [mA2]; exact hA2.2
  · rw [mB0]; exact hB0.2
  · rw [mB1]; exact hB1.2
  · rw [mB2]; exact hB2.2
  · rw [eA0]; exact hA0.1
  · rw [eA1]; exact hA1.1
  · rw [eA2]; exact hA2.1
  · rw [eB0]; exact hB0.1
  · rw [eB1]; exact hB1.1
  · rw [eB2]; exact hB2.1
  · exact d5lColCharge_le_exact_proved T ia0 ia1 ia2 ib0 ib1 ib2
      (d5lABits_proved x y t M0 c hk) (d5lABits_proved x y t M1 c hk)
      (d5lABits_proved x y t M2 c hk) (d5lBBits_proved x y t M0 c hk)
      (d5lBBits_proved x y t M1 c hk) (d5lBBits_proved x y t M2 c hk)
      mA0 mA1 mA2 mB0 mB1 mB2
      hA0.1.symm hA1.1.symm hA2.1.symm hB0.1.symm hB1.1.symm hB2.1.symm
  · have f0 : d5lWBit_proved T.a0 =
        decide (cc5DilutionRungEdge x y t c ∈ M0.val) := by
      rw [mA0, ← d5lMaskBit_w_proved, agreeA0 .w, d5lExtEdge_rungA_proved]
    have f1 : d5lWBit_proved T.a1 =
        decide (cc5DilutionRungEdge x y t c ∈ M1.val) := by
      rw [mA1, ← d5lMaskBit_w_proved, agreeA1 .w, d5lExtEdge_rungA_proved]
    have f2 : d5lWBit_proved T.a2 =
        decide (cc5DilutionRungEdge x y t c ∈ M2.val) := by
      rw [mA2, ← d5lMaskBit_w_proved, agreeA2 .w, d5lExtEdge_rungA_proved]
    exact d5lRungUncov_le_card_proved x y t M0 M1 M2 c _ _ _ f0 f1 f2





end SnarkBounds
