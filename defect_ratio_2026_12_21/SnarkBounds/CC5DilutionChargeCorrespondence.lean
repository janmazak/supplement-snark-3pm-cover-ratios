module

public import SnarkBounds.CC5DilutionColumnExtraction
public import SnarkBounds.CC5DilutionGlobalSummation
public import Cubic.Matching.External.Edmonds
public import SnarkBounds.CC5CostReflection
public import SnarkBounds.CC5InternalCost

@[expose] public section


namespace SnarkBounds

open Finset SimpleGraph


/-! Copied D5G-01I declarations (see source file) -/

/-! # D5G-01I: internal row bits map to uncovered edges (CC5 dilution)

For one active column `c` and three global perfect matchings `M0 M1 M2`
(the inputs of `d5lThreeCol_extract_proved`), map each internal pole bit
to its global edge and close the dilution-side bit-word-to-Finset correspondence.

Reading of the task: the per-row selected bits map to edges covered by
that row's matching (`d5gASelImg_sub_proved` / `d5gBSelImg_sub_proved`);
the bits selected by *none* of the three rows map to edges covered by
*none* of the three matchings, i.e. the uncovered internal image
(`d5gAUncovImg_none_proved` / `d5gBUncovImg_none_proved`). The exact
union-cardinality comparison (`d5gAUncovImg_card_proved` /
`d5gBUncovImg_card_proved`) identifies that uncovered image card with
`d5lExactInternal_proved`, and `d5gABUncov_le_charged_proved` turns it
into the per-column charged-card bound D5G-02 needs for `hcharge`
(together with `d5lColCharge_le_exact_proved`,
`d5lRungUncov_le_card_proved`, and the outgoing-lane correspondence D5G-01L).

Adapted pattern (lift analogues in parentheses):
- selected-index sets (`c5fSelIdx`): `d5gASelIdx_proved` / `d5gBSelIdx_proved`,
  identified with the generic bit-index sets (`c5fBitsIdx`) via the row-test
  correspondences (`d5lARow_ne0_proved` / `d5lBRow_ne0_proved`);
- selected-edge images (`pvSelSet`): `d5gASelImg_proved` / `d5gBSelImg_proved`
  and the three-row uncovered images;
- union card as popcount (`c5gThree_row_union_card`): reused directly after
  rewriting the semantic words to certificate-table rows with
  `d5lARow_extract_proved` / `d5lBRow_extract_proved`.
-/

/-! ## Side-A selected indices and images -/

/-- Selected side-A row indices of one matching: rows whose internal edge
lies in `M`. Dilution analogue of the lift `c5fSelIdx`. -/
def d5gASelIdx_proved (x y t : Nat)
    (M : Cubic.Matching.PerfectMatchingEdges (cc5DilutionGraph x y t))
    (c : Fin (cc5DilutionColumnCount x y t))
    (hk : cc5DilutionWord x y t c = .active) : Finset (Fin 35) :=
  Finset.univ.filter (fun k => d5lASel_proved x y t M c hk k = true)

/-- The selected-index set is the generic bit-index set of the word. -/
theorem d5gASelIdx_eq_bitsIdx_proved (x y t : Nat)
    (M : Cubic.Matching.PerfectMatchingEdges (cc5DilutionGraph x y t))
    (c : Fin (cc5DilutionColumnCount x y t))
    (hk : cc5DilutionWord x y t c = .active) :
    d5gASelIdx_proved x y t M c hk =
      c5fBitsIdx (d5lABits_proved x y t M c hk) := by
  ext k
  simp only [d5gASelIdx_proved, Finset.mem_filter, Finset.mem_univ, true_and,
    c5fBitsIdx_mem_iff]
  exact (d5lARow_ne0_proved x y t M c hk k).symm

/-- Selected side-A internal edges of one matching. Dilution analogue of
the lift `pvSelSet`. -/
def d5gASelImg_proved (x y t : Nat)
    (M : Cubic.Matching.PerfectMatchingEdges (cc5DilutionGraph x y t))
    (c : Fin (cc5DilutionColumnCount x y t))
    (hk : cc5DilutionWord x y t c = .active) :
    Finset (Sym2 (CC5DilutionVertex x y t)) :=
  (d5gASelIdx_proved x y t M c hk).image (d5lAEdge_proved x y t c hk)

/-- Union of the three side-A selected-index sets. -/
def d5gAUnionIdx_proved (x y t : Nat)
    (M0 M1 M2 : Cubic.Matching.PerfectMatchingEdges (cc5DilutionGraph x y t))
    (c : Fin (cc5DilutionColumnCount x y t))
    (hk : cc5DilutionWord x y t c = .active) : Finset (Fin 35) :=
  d5gASelIdx_proved x y t M0 c hk ∪
    (d5gASelIdx_proved x y t M1 c hk ∪ d5gASelIdx_proved x y t M2 c hk)

/-- Side-A indices selected by none of the three rows. -/
def d5gAUncovIdx_proved (x y t : Nat)
    (M0 M1 M2 : Cubic.Matching.PerfectMatchingEdges (cc5DilutionGraph x y t))
    (c : Fin (cc5DilutionColumnCount x y t))
    (hk : cc5DilutionWord x y t c = .active) : Finset (Fin 35) :=
  Finset.univ \ d5gAUnionIdx_proved x y t M0 M1 M2 c hk

/-- Side-A internal edges selected by none of the three rows: the
selected internal-edge image whose members are uncovered. -/
def d5gAUncovImg_proved (x y t : Nat)
    (M0 M1 M2 : Cubic.Matching.PerfectMatchingEdges (cc5DilutionGraph x y t))
    (c : Fin (cc5DilutionColumnCount x y t))
    (hk : cc5DilutionWord x y t c = .active) :
    Finset (Sym2 (CC5DilutionVertex x y t)) :=
  (d5gAUncovIdx_proved x y t M0 M1 M2 c hk).image
    (d5lAEdge_proved x y t c hk)

/-- The side-A row map is injective (canonical transport). -/
theorem d5gAEdge_inj_proved (x y t : Nat)
    (c : Fin (cc5DilutionColumnCount x y t))
    (hk : cc5DilutionWord x y t c = .active) :
    Function.Injective (d5lAEdge_proved x y t c hk) :=
  d5lAEdge_injective_proved x y t c hk

/-- Each selected side-A bit maps to an edge of that row's matching. -/
theorem d5gASelImg_sub_proved (x y t : Nat)
    (M : Cubic.Matching.PerfectMatchingEdges (cc5DilutionGraph x y t))
    (c : Fin (cc5DilutionColumnCount x y t))
    (hk : cc5DilutionWord x y t c = .active) :
    d5gASelImg_proved x y t M c hk ⊆ M.val := by
  intro e he
  simp only [d5gASelImg_proved, d5gASelIdx_proved, Finset.mem_image,
    Finset.mem_filter, Finset.mem_univ, true_and] at he
  obtain ⟨k, hsel, rfl⟩ := he
  exact d5lASel_sub_proved x y t M c hk k hsel

/-- Every side-A row edge lies in the internal side image. -/
theorem d5gAUncovImg_internal_proved (x y t : Nat)
    (M0 M1 M2 : Cubic.Matching.PerfectMatchingEdges (cc5DilutionGraph x y t))
    (c : Fin (cc5DilutionColumnCount x y t))
    (hk : cc5DilutionWord x y t c = .active)
    (e : Sym2 (CC5DilutionVertex x y t))
    (he : e ∈ d5gAUncovImg_proved x y t M0 M1 M2 c hk) :
    e ∈ cc5D5LInternalSide_proved x y t c .A := by
  have hmem : ∃ k, d5lAEdge_proved x y t c hk k = e := by
    simp only [d5gAUncovImg_proved, d5gAUncovIdx_proved,
      Finset.mem_image] at he
    obtain ⟨k, _, rfl⟩ := he
    exact ⟨k, rfl⟩
  obtain ⟨k, rfl⟩ := hmem
  exact d5lAEdge_mem_internal_proved x y t c hk k

/-- Every vertex of a side-A row edge carries side tag `.A`. -/
theorem d5gAImg_side_proved (x y t : Nat)
    (c : Fin (cc5DilutionColumnCount x y t))
    (hk : cc5DilutionWord x y t c = .active)
    (S : Finset (Fin 35)) (e : Sym2 (CC5DilutionVertex x y t))
    (he : e ∈ S.image (d5lAEdge_proved x y t c hk))
    (v : CC5DilutionVertex x y t) (hv : v ∈ e) : v.2.1 = .A := by
  rw [Finset.mem_image] at he
  obtain ⟨k, _, rfl⟩ := he
  obtain ⟨a, b, hfun⟩ := sym2_exists (certEdgeFun k)
  have hmap : Sym2.map (d5lAEmb_proved x y t c hk) (certEdgeFun k) =
      s(d5lAEmb_proved x y t c hk a, d5lAEmb_proved x y t c hk b) := by
    rw [hfun, Sym2.map_mk]
  have hv2 : v ∈ Sym2.map (d5lAEmb_proved x y t c hk) (certEdgeFun k) := hv
  rw [hmap, Sym2.mem_iff] at hv2
  rcases hv2 with rfl | rfl <;> rfl

/-- Each uncovered side-A image edge lies in none of the three matchings. -/
theorem d5gAUncovImg_none_proved (x y t : Nat)
    (M0 M1 M2 : Cubic.Matching.PerfectMatchingEdges (cc5DilutionGraph x y t))
    (c : Fin (cc5DilutionColumnCount x y t))
    (hk : cc5DilutionWord x y t c = .active) :
    ∀ e ∈ d5gAUncovImg_proved x y t M0 M1 M2 c hk,
      e ∉ M0.val ∧ e ∉ M1.val ∧ e ∉ M2.val := by
  intro e he
  have hmem : ∃ k, k ∈ d5gAUncovIdx_proved x y t M0 M1 M2 c hk ∧
      d5lAEdge_proved x y t c hk k = e := by
    simp only [d5gAUncovImg_proved, Finset.mem_image] at he
    obtain ⟨k, hkU, rfl⟩ := he
    exact ⟨k, hkU, rfl⟩
  obtain ⟨k, hkU, rfl⟩ := hmem
  simp only [d5gAUncovIdx_proved, d5gAUnionIdx_proved, Finset.mem_sdiff,
    Finset.mem_univ, true_and, Finset.mem_union] at hkU
  rw [not_or, not_or] at hkU
  obtain ⟨h0, h1, h2⟩ := hkU
  have n0 : d5lAEdge_proved x y t c hk k ∉ M0.val := by
    intro hm
    exact h0 (by
      simp only [d5gASelIdx_proved, Finset.mem_filter, Finset.mem_univ,
        true_and]
      exact decide_eq_true hm)
  have n1 : d5lAEdge_proved x y t c hk k ∉ M1.val := by
    intro hm
    exact h1 (by
      simp only [d5gASelIdx_proved, Finset.mem_filter, Finset.mem_univ,
        true_and]
      exact decide_eq_true hm)
  have n2 : d5lAEdge_proved x y t c hk k ∉ M2.val := by
    intro hm
    exact h2 (by
      simp only [d5gASelIdx_proved, Finset.mem_filter, Finset.mem_univ,
        true_and]
      exact decide_eq_true hm)
  exact ⟨n0, n1, n2⟩

/-- Exact union-cardinality comparison, side A: the uncovered image card
is the exact internal count `d5lExactInternal_proved`. -/
theorem d5gAUncovImg_card_proved (x y t : Nat)
    [NeZero (cc5DilutionColumnCount x y t)]
    (hx : 0 < x) (ht : 0 < t)
    (M0 M1 M2 : Cubic.Matching.PerfectMatchingEdges (cc5DilutionGraph x y t))
    (c : Fin (cc5DilutionColumnCount x y t))
    (hk : cc5DilutionWord x y t c = .active) :
    (d5gAUncovImg_proved x y t M0 M1 M2 c hk).card =
      d5lExactInternal_proved (d5lABits_proved x y t M0 c hk)
        (d5lABits_proved x y t M1 c hk) (d5lABits_proved x y t M2 c hk) := by
  have hinj := d5lAEdge_injective_proved x y t c hk
  have himg : d5gAUncovImg_proved x y t M0 M1 M2 c hk =
      (d5gAUncovIdx_proved x y t M0 M1 M2 c hk).image
        (d5lAEdge_proved x y t c hk) := rfl
  have hidx : d5gAUncovIdx_proved x y t M0 M1 M2 c hk =
      Finset.univ \ d5gAUnionIdx_proved x y t M0 M1 M2 c hk := rfl
  have hcard : (d5gAUncovImg_proved x y t M0 M1 M2 c hk).card =
      35 - (d5gAUnionIdx_proved x y t M0 M1 M2 c hk).card := by
    rw [himg, hidx, Finset.card_image_of_injective _ hinj,
      Finset.card_sdiff, Finset.inter_univ,
      Finset.card_univ, Fintype.card_fin]
  obtain ⟨i0, h0⟩ := d5lARow_extract_proved x y t hx ht M0 c hk
  obtain ⟨i1, h1⟩ := d5lARow_extract_proved x y t hx ht M1 c hk
  obtain ⟨i2, h2⟩ := d5lARow_extract_proved x y t hx ht M2 c hk
  have e0 : d5gASelIdx_proved x y t M0 c hk =
      c5fBitsIdx (certMatchingEdgeBits.getD i0.val 0) := by
    rw [h0.1, d5gASelIdx_eq_bitsIdx_proved]
  have e1 : d5gASelIdx_proved x y t M1 c hk =
      c5fBitsIdx (certMatchingEdgeBits.getD i1.val 0) := by
    rw [h1.1, d5gASelIdx_eq_bitsIdx_proved]
  have e2 : d5gASelIdx_proved x y t M2 c hk =
      c5fBitsIdx (certMatchingEdgeBits.getD i2.val 0) := by
    rw [h2.1, d5gASelIdx_eq_bitsIdx_proved]
  have hU : (d5gAUnionIdx_proved x y t M0 M1 M2 c hk).card =
      popcount64 ((certMatchingEdgeBits.getD i0.val 0) |||
        (certMatchingEdgeBits.getD i1.val 0) |||
        (certMatchingEdgeBits.getD i2.val 0)) := by
    have hunion : d5gAUnionIdx_proved x y t M0 M1 M2 c hk =
        c5fBitsIdx (certMatchingEdgeBits.getD i0.val 0) ∪
          (c5fBitsIdx (certMatchingEdgeBits.getD i1.val 0) ∪
            c5fBitsIdx (certMatchingEdgeBits.getD i2.val 0)) := by
      simp only [d5gAUnionIdx_proved, e0, e1, e2]
    rw [hunion]
    exact CC5CutAuto.c5gThree_row_union_card i0 i1 i2
  rw [hcard, hU, ← h0.1, ← h1.1, ← h2.1]
  rfl

/-- The side-A uncovered image sits inside the charged uncovered set. -/
theorem d5gAUncovImg_subset_charged_proved (x y t : Nat)
    [NeZero (cc5DilutionColumnCount x y t)]
    (M0 M1 M2 : Cubic.Matching.PerfectMatchingEdges (cc5DilutionGraph x y t))
    (c : Fin (cc5DilutionColumnCount x y t))
    (hk : cc5DilutionWord x y t c = .active) :
    d5gAUncovImg_proved x y t M0 M1 M2 c hk ⊆
      (cc5D5LChargedCol_proved x y t c) \ (M0.val ∪ M1.val ∪ M2.val) := by
  intro e he
  have hnone := d5gAUncovImg_none_proved x y t M0 M1 M2 c hk e he
  have hint : e ∈ cc5D5LInternalSide_proved x y t c .A :=
    d5gAUncovImg_internal_proved x y t M0 M1 M2 c hk e he
  rw [Finset.mem_sdiff]
  refine ⟨cc5D5LInternalSide_subset_charged_proved x y t c .A e hint, ?_⟩
  simp only [Finset.mem_union, not_or]
  exact ⟨⟨hnone.1, hnone.2.1⟩, hnone.2.2⟩

/-! ## Side-B selected indices and images (mirror) -/

/-- Selected side-B row indices of one matching. -/
def d5gBSelIdx_proved (x y t : Nat)
    (M : Cubic.Matching.PerfectMatchingEdges (cc5DilutionGraph x y t))
    (c : Fin (cc5DilutionColumnCount x y t))
    (hk : cc5DilutionWord x y t c = .active) : Finset (Fin 35) :=
  Finset.univ.filter (fun k => d5lBSel_proved x y t M c hk k = true)

/-- The side-B selected-index set is the generic bit-index set. -/
theorem d5gBSelIdx_eq_bitsIdx_proved (x y t : Nat)
    (M : Cubic.Matching.PerfectMatchingEdges (cc5DilutionGraph x y t))
    (c : Fin (cc5DilutionColumnCount x y t))
    (hk : cc5DilutionWord x y t c = .active) :
    d5gBSelIdx_proved x y t M c hk =
      c5fBitsIdx (d5lBBits_proved x y t M c hk) := by
  ext k
  simp only [d5gBSelIdx_proved, Finset.mem_filter, Finset.mem_univ, true_and,
    c5fBitsIdx_mem_iff]
  exact (d5lBRow_ne0_proved x y t M c hk k).symm

/-- Selected side-B internal edges of one matching. -/
def d5gBSelImg_proved (x y t : Nat)
    (M : Cubic.Matching.PerfectMatchingEdges (cc5DilutionGraph x y t))
    (c : Fin (cc5DilutionColumnCount x y t))
    (hk : cc5DilutionWord x y t c = .active) :
    Finset (Sym2 (CC5DilutionVertex x y t)) :=
  (d5gBSelIdx_proved x y t M c hk).image (d5lBEdge_proved x y t c hk)

/-- Union of the three side-B selected-index sets. -/
def d5gBUnionIdx_proved (x y t : Nat)
    (M0 M1 M2 : Cubic.Matching.PerfectMatchingEdges (cc5DilutionGraph x y t))
    (c : Fin (cc5DilutionColumnCount x y t))
    (hk : cc5DilutionWord x y t c = .active) : Finset (Fin 35) :=
  d5gBSelIdx_proved x y t M0 c hk ∪
    (d5gBSelIdx_proved x y t M1 c hk ∪ d5gBSelIdx_proved x y t M2 c hk)

/-- Side-B indices selected by none of the three rows. -/
def d5gBUncovIdx_proved (x y t : Nat)
    (M0 M1 M2 : Cubic.Matching.PerfectMatchingEdges (cc5DilutionGraph x y t))
    (c : Fin (cc5DilutionColumnCount x y t))
    (hk : cc5DilutionWord x y t c = .active) : Finset (Fin 35) :=
  Finset.univ \ d5gBUnionIdx_proved x y t M0 M1 M2 c hk

/-- Side-B internal edges selected by none of the three rows. -/
def d5gBUncovImg_proved (x y t : Nat)
    (M0 M1 M2 : Cubic.Matching.PerfectMatchingEdges (cc5DilutionGraph x y t))
    (c : Fin (cc5DilutionColumnCount x y t))
    (hk : cc5DilutionWord x y t c = .active) :
    Finset (Sym2 (CC5DilutionVertex x y t)) :=
  (d5gBUncovIdx_proved x y t M0 M1 M2 c hk).image
    (d5lBEdge_proved x y t c hk)

/-- The side-B row map is injective (canonical transport). -/
theorem d5gBEdge_inj_proved (x y t : Nat)
    (c : Fin (cc5DilutionColumnCount x y t))
    (hk : cc5DilutionWord x y t c = .active) :
    Function.Injective (d5lBEdge_proved x y t c hk) :=
  d5lBEdge_injective_proved x y t c hk

/-- Each selected side-B bit maps to an edge of that row's matching. -/
theorem d5gBSelImg_sub_proved (x y t : Nat)
    (M : Cubic.Matching.PerfectMatchingEdges (cc5DilutionGraph x y t))
    (c : Fin (cc5DilutionColumnCount x y t))
    (hk : cc5DilutionWord x y t c = .active) :
    d5gBSelImg_proved x y t M c hk ⊆ M.val := by
  intro e he
  simp only [d5gBSelImg_proved, d5gBSelIdx_proved, Finset.mem_image,
    Finset.mem_filter, Finset.mem_univ, true_and] at he
  obtain ⟨k, hsel, rfl⟩ := he
  exact d5lBSel_sub_proved x y t M c hk k hsel

/-- Every side-B row edge lies in the internal side image. -/
theorem d5gBUncovImg_internal_proved (x y t : Nat)
    (M0 M1 M2 : Cubic.Matching.PerfectMatchingEdges (cc5DilutionGraph x y t))
    (c : Fin (cc5DilutionColumnCount x y t))
    (hk : cc5DilutionWord x y t c = .active)
    (e : Sym2 (CC5DilutionVertex x y t))
    (he : e ∈ d5gBUncovImg_proved x y t M0 M1 M2 c hk) :
    e ∈ cc5D5LInternalSide_proved x y t c .B := by
  have hmem : ∃ k, d5lBEdge_proved x y t c hk k = e := by
    simp only [d5gBUncovImg_proved, d5gBUncovIdx_proved,
      Finset.mem_image] at he
    obtain ⟨k, _, rfl⟩ := he
    exact ⟨k, rfl⟩
  obtain ⟨k, rfl⟩ := hmem
  exact d5lBEdge_mem_internal_proved x y t c hk k

/-- Every vertex of a side-B row edge carries side tag `.B`. -/
theorem d5gBImg_side_proved (x y t : Nat)
    (c : Fin (cc5DilutionColumnCount x y t))
    (hk : cc5DilutionWord x y t c = .active)
    (S : Finset (Fin 35)) (e : Sym2 (CC5DilutionVertex x y t))
    (he : e ∈ S.image (d5lBEdge_proved x y t c hk))
    (v : CC5DilutionVertex x y t) (hv : v ∈ e) : v.2.1 = .B := by
  rw [Finset.mem_image] at he
  obtain ⟨k, _, rfl⟩ := he
  obtain ⟨a, b, hfun⟩ := sym2_exists (certEdgeFun k)
  have hmap : Sym2.map (d5lBEmb_proved x y t c hk) (certEdgeFun k) =
      s(d5lBEmb_proved x y t c hk a, d5lBEmb_proved x y t c hk b) := by
    rw [hfun, Sym2.map_mk]
  have hv2 : v ∈ Sym2.map (d5lBEmb_proved x y t c hk) (certEdgeFun k) := hv
  rw [hmap, Sym2.mem_iff] at hv2
  rcases hv2 with rfl | rfl <;> rfl

/-- Each uncovered side-B image edge lies in none of the three matchings. -/
theorem d5gBUncovImg_none_proved (x y t : Nat)
    (M0 M1 M2 : Cubic.Matching.PerfectMatchingEdges (cc5DilutionGraph x y t))
    (c : Fin (cc5DilutionColumnCount x y t))
    (hk : cc5DilutionWord x y t c = .active) :
    ∀ e ∈ d5gBUncovImg_proved x y t M0 M1 M2 c hk,
      e ∉ M0.val ∧ e ∉ M1.val ∧ e ∉ M2.val := by
  intro e he
  have hmem : ∃ k, k ∈ d5gBUncovIdx_proved x y t M0 M1 M2 c hk ∧
      d5lBEdge_proved x y t c hk k = e := by
    simp only [d5gBUncovImg_proved, Finset.mem_image] at he
    obtain ⟨k, hkU, rfl⟩ := he
    exact ⟨k, hkU, rfl⟩
  obtain ⟨k, hkU, rfl⟩ := hmem
  simp only [d5gBUncovIdx_proved, d5gBUnionIdx_proved, Finset.mem_sdiff,
    Finset.mem_univ, true_and, Finset.mem_union] at hkU
  rw [not_or, not_or] at hkU
  obtain ⟨h0, h1, h2⟩ := hkU
  have n0 : d5lBEdge_proved x y t c hk k ∉ M0.val := by
    intro hm
    exact h0 (by
      simp only [d5gBSelIdx_proved, Finset.mem_filter, Finset.mem_univ,
        true_and]
      exact decide_eq_true hm)
  have n1 : d5lBEdge_proved x y t c hk k ∉ M1.val := by
    intro hm
    exact h1 (by
      simp only [d5gBSelIdx_proved, Finset.mem_filter, Finset.mem_univ,
        true_and]
      exact decide_eq_true hm)
  have n2 : d5lBEdge_proved x y t c hk k ∉ M2.val := by
    intro hm
    exact h2 (by
      simp only [d5gBSelIdx_proved, Finset.mem_filter, Finset.mem_univ,
        true_and]
      exact decide_eq_true hm)
  exact ⟨n0, n1, n2⟩

/-- Exact union-cardinality comparison, side B. -/
theorem d5gBUncovImg_card_proved (x y t : Nat)
    [NeZero (cc5DilutionColumnCount x y t)]
    (hx : 0 < x) (ht : 0 < t)
    (M0 M1 M2 : Cubic.Matching.PerfectMatchingEdges (cc5DilutionGraph x y t))
    (c : Fin (cc5DilutionColumnCount x y t))
    (hk : cc5DilutionWord x y t c = .active) :
    (d5gBUncovImg_proved x y t M0 M1 M2 c hk).card =
      d5lExactInternal_proved (d5lBBits_proved x y t M0 c hk)
        (d5lBBits_proved x y t M1 c hk) (d5lBBits_proved x y t M2 c hk) := by
  have hinj := d5lBEdge_injective_proved x y t c hk
  have himg : d5gBUncovImg_proved x y t M0 M1 M2 c hk =
      (d5gBUncovIdx_proved x y t M0 M1 M2 c hk).image
        (d5lBEdge_proved x y t c hk) := rfl
  have hidx : d5gBUncovIdx_proved x y t M0 M1 M2 c hk =
      Finset.univ \ d5gBUnionIdx_proved x y t M0 M1 M2 c hk := rfl
  have hcard : (d5gBUncovImg_proved x y t M0 M1 M2 c hk).card =
      35 - (d5gBUnionIdx_proved x y t M0 M1 M2 c hk).card := by
    rw [himg, hidx, Finset.card_image_of_injective _ hinj,
      Finset.card_sdiff, Finset.inter_univ,
      Finset.card_univ, Fintype.card_fin]
  obtain ⟨i0, h0⟩ := d5lBRow_extract_proved x y t hx ht M0 c hk
  obtain ⟨i1, h1⟩ := d5lBRow_extract_proved x y t hx ht M1 c hk
  obtain ⟨i2, h2⟩ := d5lBRow_extract_proved x y t hx ht M2 c hk
  have e0 : d5gBSelIdx_proved x y t M0 c hk =
      c5fBitsIdx (certMatchingEdgeBits.getD i0.val 0) := by
    rw [h0.1, d5gBSelIdx_eq_bitsIdx_proved]
  have e1 : d5gBSelIdx_proved x y t M1 c hk =
      c5fBitsIdx (certMatchingEdgeBits.getD i1.val 0) := by
    rw [h1.1, d5gBSelIdx_eq_bitsIdx_proved]
  have e2 : d5gBSelIdx_proved x y t M2 c hk =
      c5fBitsIdx (certMatchingEdgeBits.getD i2.val 0) := by
    rw [h2.1, d5gBSelIdx_eq_bitsIdx_proved]
  have hU : (d5gBUnionIdx_proved x y t M0 M1 M2 c hk).card =
      popcount64 ((certMatchingEdgeBits.getD i0.val 0) |||
        (certMatchingEdgeBits.getD i1.val 0) |||
        (certMatchingEdgeBits.getD i2.val 0)) := by
    have hunion : d5gBUnionIdx_proved x y t M0 M1 M2 c hk =
        c5fBitsIdx (certMatchingEdgeBits.getD i0.val 0) ∪
          (c5fBitsIdx (certMatchingEdgeBits.getD i1.val 0) ∪
            c5fBitsIdx (certMatchingEdgeBits.getD i2.val 0)) := by
      simp only [d5gBUnionIdx_proved, e0, e1, e2]
    rw [hunion]
    exact CC5CutAuto.c5gThree_row_union_card i0 i1 i2
  rw [hcard, hU, ← h0.1, ← h1.1, ← h2.1]
  rfl

/-- The side-B uncovered image sits inside the charged uncovered set. -/
theorem d5gBUncovImg_subset_charged_proved (x y t : Nat)
    [NeZero (cc5DilutionColumnCount x y t)]
    (M0 M1 M2 : Cubic.Matching.PerfectMatchingEdges (cc5DilutionGraph x y t))
    (c : Fin (cc5DilutionColumnCount x y t))
    (hk : cc5DilutionWord x y t c = .active) :
    d5gBUncovImg_proved x y t M0 M1 M2 c hk ⊆
      (cc5D5LChargedCol_proved x y t c) \ (M0.val ∪ M1.val ∪ M2.val) := by
  intro e he
  have hnone := d5gBUncovImg_none_proved x y t M0 M1 M2 c hk e he
  have hint : e ∈ cc5D5LInternalSide_proved x y t c .B :=
    d5gBUncovImg_internal_proved x y t M0 M1 M2 c hk e he
  rw [Finset.mem_sdiff]
  refine ⟨cc5D5LInternalSide_subset_charged_proved x y t c .B e hint, ?_⟩
  simp only [Finset.mem_union, not_or]
  exact ⟨⟨hnone.1, hnone.2.1⟩, hnone.2.2⟩

/-! ## Cross-side injectivity and the combined charged bound -/

/-- Injectivity across sides: the side-A and side-B uncovered images are
disjoint (every A-image vertex carries tag `.A`, every B-image vertex
carries tag `.B`). -/
theorem d5gABUncovImg_disjoint_proved (x y t : Nat)
    (M0 M1 M2 N0 N1 N2 : Cubic.Matching.PerfectMatchingEdges (cc5DilutionGraph x y t))
    (c : Fin (cc5DilutionColumnCount x y t))
    (hk : cc5DilutionWord x y t c = .active) :
    Disjoint (d5gAUncovImg_proved x y t M0 M1 M2 c hk)
      (d5gBUncovImg_proved x y t N0 N1 N2 c hk) := by
  rw [Finset.disjoint_left]
  intro e heA heB
  obtain ⟨v, hv⟩ : ∃ v, v ∈ e :=
    Sym2.ind (fun a b => ⟨a, Sym2.mem_iff.mpr (Or.inl rfl)⟩) e
  have hA : v.2.1 = .A :=
    d5gAImg_side_proved x y t c hk
      (d5gAUncovIdx_proved x y t M0 M1 M2 c hk) e heA v hv
  have hB : v.2.1 = .B :=
    d5gBImg_side_proved x y t c hk
      (d5gBUncovIdx_proved x y t N0 N1 N2 c hk) e heB v hv
  rw [hA] at hB
  exact absurd hB (by decide)

/-- Combined internal bound for D5G-02: both exact internal counts fit
disjointly inside the charged uncovered edges at `c`. -/
theorem d5gABUncov_le_charged_proved (x y t : Nat)
    [NeZero (cc5DilutionColumnCount x y t)]
    (hx : 0 < x) (ht : 0 < t)
    (M0 M1 M2 : Cubic.Matching.PerfectMatchingEdges (cc5DilutionGraph x y t))
    (c : Fin (cc5DilutionColumnCount x y t))
    (hk : cc5DilutionWord x y t c = .active) :
    d5lExactInternal_proved (d5lABits_proved x y t M0 c hk)
        (d5lABits_proved x y t M1 c hk) (d5lABits_proved x y t M2 c hk) +
      (d5lExactInternal_proved (d5lBBits_proved x y t M0 c hk)
        (d5lBBits_proved x y t M1 c hk)
        (d5lBBits_proved x y t M2 c hk)) ≤
      ((cc5D5LChargedCol_proved x y t c) \
        (M0.val ∪ M1.val ∪ M2.val)).card := by
  have hdisj := d5gABUncovImg_disjoint_proved x y t M0 M1 M2 M0 M1 M2 c hk
  have hsubA := d5gAUncovImg_subset_charged_proved x y t M0 M1 M2 c hk
  have hsubB := d5gBUncovImg_subset_charged_proved x y t M0 M1 M2 c hk
  rw [← d5gAUncovImg_card_proved x y t hx ht M0 M1 M2 c hk,
    ← d5gBUncovImg_card_proved x y t hx ht M0 M1 M2 c hk,
    ← Finset.card_union_of_disjoint hdisj]
  exact Finset.card_le_card (Finset.union_subset hsubA hsubB)



/-! Copied D5G-01L declarations (see source file) -/

/-! # D5G-01L: outgoing lane bits map to uncovered edges (CC5 dilution)

For one column `c` and three global perfect matchings `M0 M1 M2`, map each
outgoing lane bit to its global edge `cc5DilutionLaneEdge x y t c l` and close
the dilution-side lane bit-word-to-Finset correspondence.

Reading of the task: the per-matching selected lane bits map to edges covered
by that matching (`d5gLOutSelImg_sub_proved`); the lanes selected by *none* of
the three matchings map to edges covered by *none* of them, i.e. the uncovered
lane image (`d5gLOutUncovImg_none_proved`). The exact union-cardinality
comparison (`d5gLOutUncovImg_card_proved`) identifies that uncovered image card
with the finite lane-cost count `connectorCost` of the three packed output
nibbles, and `d5gLLaneUncov_le_charged_proved` turns it into the per-column
lane-card bound D5G-02 needs for `hcharge` (together with D5G-01I, rung
`d5lRungUncov_le_card_proved`, and `d5lColCharge_le_exact_proved`). Rung edges
are kept separate because their correspondence already exists. Seam agreement with the
next column is proved at nibble level
(`d5gLOutInNibble_proved`/`d5gLAdjSeam_proved`, direct uses of
`D5LGlobalSummation.d5lOutInNibble_agree_proved` /
`D5LGlobalSummation.d5lAdjSeam_agree_proved`) and at edge level
(`d5gLLaneSeam0_proved` .. `d5gLLaneSeam3_proved`: each outgoing lane at `c`
is the corresponding incoming lane edge at `nxt = Next c`).

Lane/bit dictionary used throughout (canonical out-lane identities):
- lane 0 = `A.u` tail (`d5lAMaskAu_out0_proved`, `d5lExtEdge_out0_proved`),
- lane 1 = `A.v` tail (`d5lAMaskAv_out1_proved`, `d5lExtEdge_out1_proved`),
- lane 2 = `B.y` tail (`d5lBMaskBy_lane2_proved`, `d5lExtEdge_out2_proved`),
- lane 3 = `B.u` tail (`d5lBMaskBu_lane3_proved`, `d5lExtEdge_out3_proved`).
These are exactly the four bits read by `outputLane4` (block 0 bits 0,1 and
block 1 bits 4,0), so the output nibble of one matching is the lane-incidence
vector of that matching.
-/

/-! ## Outgoing-lane selected indices and images -/

/-- Selected outgoing-lane indices of one matching: lanes whose global edge
lies in `M`. -/
def d5gLOutSelIdx_proved (x y t : Nat) [NeZero (cc5DilutionColumnCount x y t)]
    (M : Cubic.Matching.PerfectMatchingEdges (cc5DilutionGraph x y t))
    (c : Fin (cc5DilutionColumnCount x y t)) : Finset (Fin 4) :=
  Finset.univ.filter
    (fun l => decide (cc5DilutionLaneEdge x y t c l ∈ M.val) = true)

/-- Membership in the selected-index set is lane membership in `M`. -/
theorem d5gLOutSelIdx_mem_proved (x y t : Nat)
    [NeZero (cc5DilutionColumnCount x y t)]
    (M : Cubic.Matching.PerfectMatchingEdges (cc5DilutionGraph x y t))
    (c : Fin (cc5DilutionColumnCount x y t)) (l : Fin 4) :
    l ∈ d5gLOutSelIdx_proved x y t M c ↔
      cc5DilutionLaneEdge x y t c l ∈ M.val := by
  simp only [d5gLOutSelIdx_proved, Finset.mem_filter, Finset.mem_univ,
    true_and, decide_eq_true_eq]

/-- Selected outgoing-lane edges of one matching. -/
def d5gLOutSelImg_proved (x y t : Nat) [NeZero (cc5DilutionColumnCount x y t)]
    (M : Cubic.Matching.PerfectMatchingEdges (cc5DilutionGraph x y t))
    (c : Fin (cc5DilutionColumnCount x y t)) :
    Finset (Sym2 (CC5DilutionVertex x y t)) :=
  (d5gLOutSelIdx_proved x y t M c).image (cc5DilutionLaneEdge x y t c)

/-- Union of the three selected outgoing-lane index sets. -/
def d5gLOutUnionIdx_proved (x y t : Nat) [NeZero (cc5DilutionColumnCount x y t)]
    (M0 M1 M2 : Cubic.Matching.PerfectMatchingEdges (cc5DilutionGraph x y t))
    (c : Fin (cc5DilutionColumnCount x y t)) : Finset (Fin 4) :=
  d5gLOutSelIdx_proved x y t M0 c ∪
    (d5gLOutSelIdx_proved x y t M1 c ∪ d5gLOutSelIdx_proved x y t M2 c)

/-- Outgoing-lane indices selected by none of the three matchings. -/
def d5gLOutUncovIdx_proved (x y t : Nat) [NeZero (cc5DilutionColumnCount x y t)]
    (M0 M1 M2 : Cubic.Matching.PerfectMatchingEdges (cc5DilutionGraph x y t))
    (c : Fin (cc5DilutionColumnCount x y t)) : Finset (Fin 4) :=
  Finset.univ \ d5gLOutUnionIdx_proved x y t M0 M1 M2 c

/-- Outgoing-lane edges selected by none of the three matchings: the lane
image whose members are uncovered. -/
def d5gLOutUncovImg_proved (x y t : Nat) [NeZero (cc5DilutionColumnCount x y t)]
    (M0 M1 M2 : Cubic.Matching.PerfectMatchingEdges (cc5DilutionGraph x y t))
    (c : Fin (cc5DilutionColumnCount x y t)) :
    Finset (Sym2 (CC5DilutionVertex x y t)) :=
  (d5gLOutUncovIdx_proved x y t M0 M1 M2 c).image
    (cc5DilutionLaneEdge x y t c)

/-- The outgoing-lane edge map is injective across the column (canonical
lane injectivity). -/
theorem d5gLOutEdge_inj_proved (x y t : Nat)
    [NeZero (cc5DilutionColumnCount x y t)]
    (hx : 0 < x) (ht : 0 < t)
    (c : Fin (cc5DilutionColumnCount x y t)) :
    Function.Injective (cc5DilutionLaneEdge x y t c) :=
  d5cSLane_injective_proved x y t hx ht c

/-- Each selected outgoing-lane bit maps to an edge of that matching. -/
theorem d5gLOutSelImg_sub_proved (x y t : Nat)
    [NeZero (cc5DilutionColumnCount x y t)]
    (M : Cubic.Matching.PerfectMatchingEdges (cc5DilutionGraph x y t))
    (c : Fin (cc5DilutionColumnCount x y t)) :
    d5gLOutSelImg_proved x y t M c ⊆ M.val := by
  intro e he
  simp only [d5gLOutSelImg_proved, d5gLOutSelIdx_proved, Finset.mem_image,
    Finset.mem_filter, Finset.mem_univ, true_and] at he
  obtain ⟨l, hsel, rfl⟩ := he
  exact of_decide_eq_true hsel

/-- Union membership is the covered-by-some-matching disjunction. -/
theorem d5gLOutUnionIdx_mem_proved (x y t : Nat)
    [NeZero (cc5DilutionColumnCount x y t)]
    (M0 M1 M2 : Cubic.Matching.PerfectMatchingEdges (cc5DilutionGraph x y t))
    (c : Fin (cc5DilutionColumnCount x y t)) (l : Fin 4) :
    l ∈ d5gLOutUnionIdx_proved x y t M0 M1 M2 c ↔
      (cc5DilutionLaneEdge x y t c l ∈ M0.val ∨
        cc5DilutionLaneEdge x y t c l ∈ M1.val ∨
        cc5DilutionLaneEdge x y t c l ∈ M2.val) := by
  simp only [d5gLOutUnionIdx_proved, d5gLOutSelIdx_proved, Finset.mem_union,
    Finset.mem_filter, Finset.mem_univ, true_and, decide_eq_true_eq]

/-- Each uncovered lane image edge lies in none of the three matchings. -/
theorem d5gLOutUncovImg_none_proved (x y t : Nat)
    [NeZero (cc5DilutionColumnCount x y t)]
    (M0 M1 M2 : Cubic.Matching.PerfectMatchingEdges (cc5DilutionGraph x y t))
    (c : Fin (cc5DilutionColumnCount x y t)) :
    ∀ e ∈ d5gLOutUncovImg_proved x y t M0 M1 M2 c,
      e ∉ M0.val ∧ e ∉ M1.val ∧ e ∉ M2.val := by
  intro e he
  have hmem : ∃ l, l ∈ d5gLOutUncovIdx_proved x y t M0 M1 M2 c ∧
      cc5DilutionLaneEdge x y t c l = e := by
    simp only [d5gLOutUncovImg_proved, Finset.mem_image] at he
    obtain ⟨l, hlU, rfl⟩ := he
    exact ⟨l, hlU, rfl⟩
  obtain ⟨l, hlU, rfl⟩ := hmem
  simp only [d5gLOutUncovIdx_proved, d5gLOutUnionIdx_proved,
    d5gLOutSelIdx_proved, Finset.mem_sdiff, Finset.mem_univ, true_and,
    Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and] at hlU
  rw [not_or, not_or] at hlU
  obtain ⟨h0, h1, h2⟩ := hlU
  have n0 : cc5DilutionLaneEdge x y t c l ∉ M0.val := by
    intro hm
    exact h0 (decide_eq_true hm)
  have n1 : cc5DilutionLaneEdge x y t c l ∉ M1.val := by
    intro hm
    exact h1 (decide_eq_true hm)
  have n2 : cc5DilutionLaneEdge x y t c l ∉ M2.val := by
    intro hm
    exact h2 (decide_eq_true hm)
  exact ⟨n0, n1, n2⟩

/-- Every uncovered lane image edge is a charged edge of its column. -/
theorem d5gLOutUncovImg_charged_proved (x y t : Nat)
    [NeZero (cc5DilutionColumnCount x y t)]
    (M0 M1 M2 : Cubic.Matching.PerfectMatchingEdges (cc5DilutionGraph x y t))
    (c : Fin (cc5DilutionColumnCount x y t))
    (e : Sym2 (CC5DilutionVertex x y t))
    (he : e ∈ d5gLOutUncovImg_proved x y t M0 M1 M2 c) :
    e ∈ cc5D5LChargedCol_proved x y t c := by
  simp only [d5gLOutUncovImg_proved, Finset.mem_image] at he
  obtain ⟨l, _, rfl⟩ := he
  exact cc5D5LLane_mem_charged_proved x y t c l

/-- The uncovered lane image sits inside the charged uncovered set. -/
theorem d5gLOutUncovImg_subset_charged_proved (x y t : Nat)
    [NeZero (cc5DilutionColumnCount x y t)]
    (M0 M1 M2 : Cubic.Matching.PerfectMatchingEdges (cc5DilutionGraph x y t))
    (c : Fin (cc5DilutionColumnCount x y t)) :
    d5gLOutUncovImg_proved x y t M0 M1 M2 c ⊆
      (cc5D5LChargedCol_proved x y t c) \ (M0.val ∪ M1.val ∪ M2.val) := by
  intro e he
  have hnone := d5gLOutUncovImg_none_proved x y t M0 M1 M2 c e he
  have hch := d5gLOutUncovImg_charged_proved x y t M0 M1 M2 c e he
  rw [Finset.mem_sdiff]
  refine ⟨hch, ?_⟩
  simp only [Finset.mem_union, not_or]
  exact ⟨⟨hnone.1, hnone.2.1⟩, hnone.2.2⟩

/-! ## Nibble tabulation and the pure lane-cost identity -/

/-- The output nibble of one matching is its lane-incidence vector: bit `l`
is set iff lane `l` lies in `M`. Uses the canonical mask-shape reflection
(`d5lMaskOf_proved` / `d5lNibbleVals_tabulate_proved`) plus the four
outgoing-lane edge identities. -/
theorem d5gLOutNib_tab_proved (x y t : Nat)
    [NeZero (cc5DilutionColumnCount x y t)]
    (M : Cubic.Matching.PerfectMatchingEdges (cc5DilutionGraph x y t))
    (c : Fin (cc5DilutionColumnCount x y t)) :
    (outputLane4 (d5lAMask_proved x y t M c)
      (d5lBMask_proved x y t M c)).toNat =
      (if decide (cc5DilutionLaneEdge x y t c 0 ∈ M.val) then 1 else 0) +
      (if decide (cc5DilutionLaneEdge x y t c 1 ∈ M.val) then 2 else 0) +
      (if decide (cc5DilutionLaneEdge x y t c 2 ∈ M.val) then 4 else 0) +
      (if decide (cc5DilutionLaneEdge x y t c 3 ∈ M.val) then 8 else 0) := by
  have eA : d5lAMask_proved x y t M c = D5LGlobalSummation.d5lMaskOf_proved
      (decide (d5lExtEdge_proved x y t c .A .u ∈ M.val))
      (decide (d5lExtEdge_proved x y t c .A .v ∈ M.val))
      (decide (d5lExtEdge_proved x y t c .A .w ∈ M.val))
      (decide (d5lExtEdge_proved x y t c .A .x ∈ M.val))
      (decide (d5lExtEdge_proved x y t c .A .y ∈ M.val)) := rfl
  have eB : d5lBMask_proved x y t M c = D5LGlobalSummation.d5lMaskOf_proved
      (decide (d5lExtEdge_proved x y t c .B .u ∈ M.val))
      (decide (d5lExtEdge_proved x y t c .B .v ∈ M.val))
      (decide (d5lExtEdge_proved x y t c .B .w ∈ M.val))
      (decide (d5lExtEdge_proved x y t c .B .x ∈ M.val))
      (decide (d5lExtEdge_proved x y t c .B .y ∈ M.val)) := rfl
  rw [eA, eB,
    (D5LGlobalSummation.d5lNibbleVals_tabulate_proved _ _ _ _ _ _ _ _ _ _).1,
    d5lExtEdge_out0_proved x y t c, d5lExtEdge_out1_proved x y t c,
    d5lExtEdge_out2_proved x y t c, d5lExtEdge_out3_proved x y t c]

/-- Pure finite identity: `connectorCost` of three packed lane nibbles counts
exactly the lanes taken by no matching (closed 12-bit table). -/
theorem d5gLLaneCost_bool_proved
    (a0 a1 a2 a3 b0 b1 b2 b3 c0 c1 c2 c3 : Bool) :
    connectorCost ((((if a0 then 1 else 0) + (if a1 then 2 else 0) +
      (if a2 then 4 else 0) + (if a3 then 8 else 0) +
      16 * ((if b0 then 1 else 0) + (if b1 then 2 else 0) +
        (if b2 then 4 else 0) + (if b3 then 8 else 0)) +
      256 * ((if c0 then 1 else 0) + (if c1 then 2 else 0) +
        (if c2 then 4 else 0) + (if c3 then 8 else 0)) : Nat)).toUInt32) =
    ((if (!a0 && !b0 && !c0) then 1 else 0) +
      (if (!a1 && !b1 && !c1) then 1 else 0) +
      (if (!a2 && !b2 && !c2) then 1 else 0) +
      (if (!a3 && !b3 && !c3) then 1 else 0)) := by
  decide +revert

/-! ## Exact union-cardinality comparison -/

/-- The union of the three selected lane-index sets, as a covered-lane
filter. -/
theorem d5gLOutUnionIdx_filter_proved (x y t : Nat)
    [NeZero (cc5DilutionColumnCount x y t)]
    (M0 M1 M2 : Cubic.Matching.PerfectMatchingEdges (cc5DilutionGraph x y t))
    (c : Fin (cc5DilutionColumnCount x y t)) :
    d5gLOutUnionIdx_proved x y t M0 M1 M2 c =
      Finset.univ.filter (fun l => cc5DilutionLaneEdge x y t c l ∈ M0.val ∨
        cc5DilutionLaneEdge x y t c l ∈ M1.val ∨
        cc5DilutionLaneEdge x y t c l ∈ M2.val) := by
  ext l
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  exact d5gLOutUnionIdx_mem_proved x y t M0 M1 M2 c l

/-- Per-lane complement: the covered indicator plus the uncovered indicator
is one. -/
theorem d5gLOutLane_compl_proved (x y t : Nat)
    [NeZero (cc5DilutionColumnCount x y t)]
    (M0 M1 M2 : Cubic.Matching.PerfectMatchingEdges (cc5DilutionGraph x y t))
    (c : Fin (cc5DilutionColumnCount x y t)) (l : Fin 4) :
    (if cc5DilutionLaneEdge x y t c l ∈ M0.val ∨
        cc5DilutionLaneEdge x y t c l ∈ M1.val ∨
        cc5DilutionLaneEdge x y t c l ∈ M2.val then (1 : Nat) else 0) +
      (if (!decide (cc5DilutionLaneEdge x y t c l ∈ M0.val) &&
        !decide (cc5DilutionLaneEdge x y t c l ∈ M1.val) &&
        !decide (cc5DilutionLaneEdge x y t c l ∈ M2.val)) then 1 else 0) = 1 := by
  by_cases h0 : cc5DilutionLaneEdge x y t c l ∈ M0.val <;>
    by_cases h1 : cc5DilutionLaneEdge x y t c l ∈ M1.val <;>
    by_cases h2 : cc5DilutionLaneEdge x y t c l ∈ M2.val <;>
    simp [h0, h1, h2]

/-- Exact union-cardinality comparison: the uncovered lane image card is the
finite lane-cost count `connectorCost` of the three packed output nibbles. -/
theorem d5gLOutUncovImg_card_proved (x y t : Nat)
    [NeZero (cc5DilutionColumnCount x y t)]
    (hx : 0 < x) (ht : 0 < t)
    (M0 M1 M2 : Cubic.Matching.PerfectMatchingEdges (cc5DilutionGraph x y t))
    (c : Fin (cc5DilutionColumnCount x y t)) :
    (d5gLOutUncovImg_proved x y t M0 M1 M2 c).card =
      connectorCost (((outputLane4 (d5lAMask_proved x y t M0 c)
        (d5lBMask_proved x y t M0 c)).toNat +
        16 * (outputLane4 (d5lAMask_proved x y t M1 c)
          (d5lBMask_proved x y t M1 c)).toNat +
        256 * (outputLane4 (d5lAMask_proved x y t M2 c)
          (d5lBMask_proved x y t M2 c)).toNat).toUInt32) := by
  have hinj := d5cSLane_injective_proved x y t hx ht c
  have himg : d5gLOutUncovImg_proved x y t M0 M1 M2 c =
      (d5gLOutUncovIdx_proved x y t M0 M1 M2 c).image
        (cc5DilutionLaneEdge x y t c) := rfl
  have hidx : d5gLOutUncovIdx_proved x y t M0 M1 M2 c =
      Finset.univ \ d5gLOutUnionIdx_proved x y t M0 M1 M2 c := rfl
  have hcard : (d5gLOutUncovImg_proved x y t M0 M1 M2 c).card =
      4 - (d5gLOutUnionIdx_proved x y t M0 M1 M2 c).card := by
    rw [himg, hidx, Finset.card_image_of_injective _ hinj,
      Finset.card_sdiff, Finset.inter_univ,
      Finset.card_univ, Fintype.card_fin]
  have hcardU : (d5gLOutUnionIdx_proved x y t M0 M1 M2 c).card =
      ∑ l : Fin 4, (if cc5DilutionLaneEdge x y t c l ∈ M0.val ∨
        cc5DilutionLaneEdge x y t c l ∈ M1.val ∨
        cc5DilutionLaneEdge x y t c l ∈ M2.val then 1 else 0) := by
    rw [d5gLOutUnionIdx_filter_proved x y t M0 M1 M2 c,
      Finset.card_eq_sum_ones, Finset.sum_filter]
  have htab0 := d5gLOutNib_tab_proved x y t M0 c
  have htab1 := d5gLOutNib_tab_proved x y t M1 c
  have htab2 := d5gLOutNib_tab_proved x y t M2 c
  have hcost := d5gLLaneCost_bool_proved
    (decide (cc5DilutionLaneEdge x y t c 0 ∈ M0.val))
    (decide (cc5DilutionLaneEdge x y t c 1 ∈ M0.val))
    (decide (cc5DilutionLaneEdge x y t c 2 ∈ M0.val))
    (decide (cc5DilutionLaneEdge x y t c 3 ∈ M0.val))
    (decide (cc5DilutionLaneEdge x y t c 0 ∈ M1.val))
    (decide (cc5DilutionLaneEdge x y t c 1 ∈ M1.val))
    (decide (cc5DilutionLaneEdge x y t c 2 ∈ M1.val))
    (decide (cc5DilutionLaneEdge x y t c 3 ∈ M1.val))
    (decide (cc5DilutionLaneEdge x y t c 0 ∈ M2.val))
    (decide (cc5DilutionLaneEdge x y t c 1 ∈ M2.val))
    (decide (cc5DilutionLaneEdge x y t c 2 ∈ M2.val))
    (decide (cc5DilutionLaneEdge x y t c 3 ∈ M2.val))
  rw [← htab0, ← htab1, ← htab2] at hcost
  have e0 := d5gLOutLane_compl_proved x y t M0 M1 M2 c 0
  have e1 := d5gLOutLane_compl_proved x y t M0 M1 M2 c 1
  have e2 := d5gLOutLane_compl_proved x y t M0 M1 M2 c 2
  have e3 := d5gLOutLane_compl_proved x y t M0 M1 M2 c 3
  rw [hcard, hcardU, Fin.sum_univ_four, hcost]
  omega

/-- Column-state projection form for D5G-02: with the extracted masks of
`d5lThreeCol_extract_proved`, the finite lane part of `d5lColCharge_proved`
is the uncovered lane image card. -/
theorem d5gLLaneExact_T_proved (x y t : Nat)
    [NeZero (cc5DilutionColumnCount x y t)]
    (hx : 0 < x) (ht : 0 < t)
    (M0 M1 M2 : Cubic.Matching.PerfectMatchingEdges (cc5DilutionGraph x y t))
    (c : Fin (cc5DilutionColumnCount x y t))
    (T : D5LColMasks_proved)
    (hA0 : T.a0 = d5lAMask_proved x y t M0 c)
    (hA1 : T.a1 = d5lAMask_proved x y t M1 c)
    (hA2 : T.a2 = d5lAMask_proved x y t M2 c)
    (hB0 : T.b0 = d5lBMask_proved x y t M0 c)
    (hB1 : T.b1 = d5lBMask_proved x y t M1 c)
    (hB2 : T.b2 = d5lBMask_proved x y t M2 c) :
    connectorCost (((outputLane4 T.a0 T.b0).toNat +
      16 * (outputLane4 T.a1 T.b1).toNat +
      256 * (outputLane4 T.a2 T.b2).toNat).toUInt32) =
      (d5gLOutUncovImg_proved x y t M0 M1 M2 c).card := by
  rw [hA0, hA1, hA2, hB0, hB1, hB2]
  exact (d5gLOutUncovImg_card_proved x y t hx ht M0 M1 M2 c).symm

/-- Lane-only charged bound for D5G-02: the finite lane-cost count fits
inside the charged uncovered edges at `c`. -/
theorem d5gLLaneUncov_le_charged_proved (x y t : Nat)
    [NeZero (cc5DilutionColumnCount x y t)]
    (hx : 0 < x) (ht : 0 < t)
    (M0 M1 M2 : Cubic.Matching.PerfectMatchingEdges (cc5DilutionGraph x y t))
    (c : Fin (cc5DilutionColumnCount x y t)) :
    connectorCost (((outputLane4 (d5lAMask_proved x y t M0 c)
      (d5lBMask_proved x y t M0 c)).toNat +
      16 * (outputLane4 (d5lAMask_proved x y t M1 c)
        (d5lBMask_proved x y t M1 c)).toNat +
      256 * (outputLane4 (d5lAMask_proved x y t M2 c)
        (d5lBMask_proved x y t M2 c)).toNat).toUInt32) ≤
      ((cc5D5LChargedCol_proved x y t c) \
        (M0.val ∪ M1.val ∪ M2.val)).card := by
  rw [← d5gLOutUncovImg_card_proved x y t hx ht M0 M1 M2 c]
  exact Finset.card_le_card
    (d5gLOutUncovImg_subset_charged_proved x y t M0 M1 M2 c)

/-! ## Seam agreement with the next column -/

/-- Nibble-level seam agreement: the output nibble at `c` equals the input
nibble at `nxt = Next c` (direct use of the canonical correspondence). -/
theorem d5gLOutInNibble_proved (x y t : Nat)
    [NeZero (cc5DilutionColumnCount x y t)]
    (M : Cubic.Matching.PerfectMatchingEdges (cc5DilutionGraph x y t))
    (c nxt : Fin (cc5DilutionColumnCount x y t))
    (hnext : cc5DilutionNext x y t c = nxt) :
    (outputLane4 (d5lAMask_proved x y t M c)
      (d5lBMask_proved x y t M c)).toNat =
      (inputLane4 (d5lAMask_proved x y t M nxt)
        (d5lBMask_proved x y t M nxt)).toNat :=
  D5LGlobalSummation.d5lOutInNibble_agree_proved x y t M c nxt hnext

/-- Column-state seam agreement: the outgoing packed boundary at `c` equals
the incoming packed boundary at `nxt` (direct use of the canonical correspondence,
in `d5lThreeCol_extract_proved` projection shape). -/
theorem d5gLAdjSeam_proved (x y t : Nat)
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
    d5lColOut_proved T = d5lColIn_proved T' :=
  D5LGlobalSummation.d5lAdjSeam_agree_proved x y t M0 M1 M2 c nxt hnext
    T T' hA0 hA1 hA2 hB0 hB1 hB2 hA0' hA1' hA2' hB0' hB1' hB2'

/-- Edge-level seam, lane 0: the outgoing lane at `c` is the incoming lane
edge at `nxt` (head terminal `B.v`). -/
theorem d5gLLaneSeam0_proved (x y t : Nat)
    [NeZero (cc5DilutionColumnCount x y t)]
    (c nxt : Fin (cc5DilutionColumnCount x y t))
    (hnext : cc5DilutionNext x y t c = nxt) :
    cc5DilutionLaneEdge x y t c 0 =
      d5lExtEdge_proved x y t nxt .B .v := by
  have hprev : cc5DilutionPrev x y t nxt = c := by
    rw [← hnext]
    exact cc5DilutionPrev_next x y t c
  have h := d5lExtEdge_in0_proved x y t nxt
  rw [hprev] at h
  exact h.symm

/-- Edge-level seam, lane 1 (head terminal `B.x`). -/
theorem d5gLLaneSeam1_proved (x y t : Nat)
    [NeZero (cc5DilutionColumnCount x y t)]
    (c nxt : Fin (cc5DilutionColumnCount x y t))
    (hnext : cc5DilutionNext x y t c = nxt) :
    cc5DilutionLaneEdge x y t c 1 =
      d5lExtEdge_proved x y t nxt .B .x := by
  have hprev : cc5DilutionPrev x y t nxt = c := by
    rw [← hnext]
    exact cc5DilutionPrev_next x y t c
  have h := d5lExtEdge_in1_proved x y t nxt
  rw [hprev] at h
  exact h.symm

/-- Edge-level seam, lane 2 (head terminal `A.x`). -/
theorem d5gLLaneSeam2_proved (x y t : Nat)
    [NeZero (cc5DilutionColumnCount x y t)]
    (c nxt : Fin (cc5DilutionColumnCount x y t))
    (hnext : cc5DilutionNext x y t c = nxt) :
    cc5DilutionLaneEdge x y t c 2 =
      d5lExtEdge_proved x y t nxt .A .x := by
  have hprev : cc5DilutionPrev x y t nxt = c := by
    rw [← hnext]
    exact cc5DilutionPrev_next x y t c
  have h := d5lExtEdge_in2_proved x y t nxt
  rw [hprev] at h
  exact h.symm

/-- Edge-level seam, lane 3 (head terminal `A.y`). -/
theorem d5gLLaneSeam3_proved (x y t : Nat)
    [NeZero (cc5DilutionColumnCount x y t)]
    (c nxt : Fin (cc5DilutionColumnCount x y t))
    (hnext : cc5DilutionNext x y t c = nxt) :
    cc5DilutionLaneEdge x y t c 3 =
      d5lExtEdge_proved x y t nxt .A .y := by
  have hprev : cc5DilutionPrev x y t nxt = c := by
    rw [← hnext]
    exact cc5DilutionPrev_next x y t c
  have h := d5lExtEdge_in3_proved x y t nxt
  rw [hprev] at h
  exact h.symm

/-! ## Disjointness from internal sides and the rung (for D5G-02) -/

/-- The uncovered lane image is disjoint from each internal side image:
lane edges span `c` to `Next c` while internal edges stay inside `c`. -/
theorem d5gLOutUncov_disjoint_internal_proved (x y t : Nat)
    [NeZero (cc5DilutionColumnCount x y t)]
    (hx : 0 < x) (ht : 0 < t)
    (M0 M1 M2 : Cubic.Matching.PerfectMatchingEdges (cc5DilutionGraph x y t))
    (c : Fin (cc5DilutionColumnCount x y t)) (side : CC5Side) :
    Disjoint (d5gLOutUncovImg_proved x y t M0 M1 M2 c)
      (cc5D5LInternalSide_proved x y t c side) := by
  rw [Finset.disjoint_left]
  intro e heL heI
  obtain ⟨l, _, rfl⟩ := Finset.mem_image.mp heL
  have hm : d5cSLaneHead x y t c l ∈ cc5DilutionLaneEdge x y t c l := by
    rw [← d5cSLaneEdge_proved]
    exact Sym2.mem_iff.mpr (Or.inr rfl)
  have hc := (d5lInternalSide_endpoints_proved x y t c side _ heI _ hm).1
  have hh : (d5cSLaneHead x y t c l).1 = cc5DilutionNext x y t c :=
    d5cSLaneHead_col_proved x y t c l
  rw [hh] at hc
  exact cc5D5LNext_ne_proved x y t hx ht c hc

/-- No uncovered lane image edge is the rung: the rung stays inside `c`
while every lane reaches `Next c`. -/
theorem d5gLOutUncov_ne_rung_proved (x y t : Nat)
    [NeZero (cc5DilutionColumnCount x y t)]
    (hx : 0 < x) (ht : 0 < t)
    (M0 M1 M2 : Cubic.Matching.PerfectMatchingEdges (cc5DilutionGraph x y t))
    (c : Fin (cc5DilutionColumnCount x y t))
    (e : Sym2 (CC5DilutionVertex x y t))
    (he : e ∈ d5gLOutUncovImg_proved x y t M0 M1 M2 c) :
    e ≠ cc5DilutionRungEdge x y t c := by
  obtain ⟨l, _, rfl⟩ := Finset.mem_image.mp he
  intro hcon
  have hm : d5cSLaneHead x y t c l ∈ cc5DilutionLaneEdge x y t c l := by
    rw [← d5cSLaneEdge_proved]
    exact Sym2.mem_iff.mpr (Or.inr rfl)
  rw [hcon, ← d5cSRungEdge_proved x y t c, Sym2.mem_iff] at hm
  have hh : (d5cSLaneHead x y t c l).1 = cc5DilutionNext x y t c :=
    d5cSLaneHead_col_proved x y t c l
  rcases hm with h | h
  · have htail : (d5cSRungTail x y t c).1 = c := rfl
    have hcc : cc5DilutionNext x y t c = c := by
      rw [← hh, h]
      exact htail
    exact cc5D5LNext_ne_proved x y t hx ht c hcc
  · have hhead : (d5cSRungHead x y t c).1 = c := rfl
    have hcc : cc5DilutionNext x y t c = c := by
      rw [← hh, h]
      exact hhead
    exact cc5D5LNext_ne_proved x y t hx ht c hcc

/-- Finset form of rung disjointness. -/
theorem d5gLOutUncov_disjoint_rung_proved (x y t : Nat)
    [NeZero (cc5DilutionColumnCount x y t)]
    (hx : 0 < x) (ht : 0 < t)
    (M0 M1 M2 : Cubic.Matching.PerfectMatchingEdges (cc5DilutionGraph x y t))
    (c : Fin (cc5DilutionColumnCount x y t)) :
    Disjoint (d5gLOutUncovImg_proved x y t M0 M1 M2 c)
      {cc5DilutionRungEdge x y t c} := by
  rw [Finset.disjoint_left]
  intro e heL heS
  rw [Finset.mem_singleton] at heS
  exact d5gLOutUncov_ne_rung_proved x y t hx ht M0 M1 M2 c e heL heS



/-! # D5G-02: per-column charge domination (CC5 dilution)

Dependencies: D5G-01I (internal uncovered images, copied above) and D5G-01L
(lane uncovered images, copied above). This section combines them with the
canonical `D5LGlobalSummation.d5lColCharge_le_exact_proved` (finite charge
decomposition) and `D5LGlobalSummation.d5lRungUncov_le_card_proved` (rung
correspondence) to discharge the `hcharge` premise of
`D5LGlobalSummation.cc5DilutionGraph_uncovered_lower_proved`.

At one active column `c` with three global perfect matchings `M0 M1 M2` and
an extracted column state `T`, four pairwise-disjoint uncovered edge sets sit
inside the charged uncovered set
`U := (cc5D5LChargedCol_proved x y t c) \ (M0.val ∪ M1.val ∪ M2.val)`:
- `S_A`, `S_B`: internal uncovered images (D5G-01I);
- `S_L`: outgoing-lane uncovered image (D5G-01L);
- `S_R`: conditional rung singleton (`d5g02RungImg_proved` below).
Their cards are exactly the four exact-count terms of the finite charge
decomposition, so the finite charge `d5lColCharge_proved T` is bounded by
`U.card`. The final `d5g02Hcharge_proved` is stated in `Tfam` shape so that
D5G-03 (canonical four-column family) can feed it directly into the
conditional global summation.
-/

/-- Conditional rung image: `{rung}` iff no matching covers the rung,
`∅` otherwise. Its card is the exact rung count. -/
def d5g02RungImg_proved (x y t : Nat)
    (M0 M1 M2 : Cubic.Matching.PerfectMatchingEdges (cc5DilutionGraph x y t))
    (c : Fin (cc5DilutionColumnCount x y t)) :
    Finset (Sym2 (CC5DilutionVertex x y t)) :=
  if decide (cc5DilutionRungEdge x y t c ∈ M0.val) ||
      decide (cc5DilutionRungEdge x y t c ∈ M1.val) ||
      decide (cc5DilutionRungEdge x y t c ∈ M2.val) then ∅
  else {cc5DilutionRungEdge x y t c}

/-- The conditional rung image card is the exact rung count. -/
theorem d5g02RungImg_card_proved (x y t : Nat)
    (M0 M1 M2 : Cubic.Matching.PerfectMatchingEdges (cc5DilutionGraph x y t))
    (c : Fin (cc5DilutionColumnCount x y t))
    (w0 w1 w2 : Bool)
    (h0 : w0 = decide (cc5DilutionRungEdge x y t c ∈ M0.val))
    (h1 : w1 = decide (cc5DilutionRungEdge x y t c ∈ M1.val))
    (h2 : w2 = decide (cc5DilutionRungEdge x y t c ∈ M2.val)) :
    (d5g02RungImg_proved x y t M0 M1 M2 c).card =
      d5lExactRung_proved w0 w1 w2 := by
  have hc : (decide (cc5DilutionRungEdge x y t c ∈ M0.val) ||
      decide (cc5DilutionRungEdge x y t c ∈ M1.val) ||
      decide (cc5DilutionRungEdge x y t c ∈ M2.val)) = (w0 || w1 || w2) := by
    rw [← h0, ← h1, ← h2]
  unfold d5g02RungImg_proved d5lExactRung_proved
  rw [hc]
  by_cases h : (w0 || w1 || w2) = true <;> simp [h]

/-- The conditional rung image sits inside the charged uncovered set. -/
theorem d5g02RungImg_subset_charged_proved (x y t : Nat)
    [NeZero (cc5DilutionColumnCount x y t)]
    (M0 M1 M2 : Cubic.Matching.PerfectMatchingEdges (cc5DilutionGraph x y t))
    (c : Fin (cc5DilutionColumnCount x y t)) :
    d5g02RungImg_proved x y t M0 M1 M2 c ⊆
      (cc5D5LChargedCol_proved x y t c) \ (M0.val ∪ M1.val ∪ M2.val) := by
  unfold d5g02RungImg_proved
  by_cases h : (decide (cc5DilutionRungEdge x y t c ∈ M0.val) ||
      decide (cc5DilutionRungEdge x y t c ∈ M1.val) ||
      decide (cc5DilutionRungEdge x y t c ∈ M2.val)) = true
  · rw [ite_eq_left h]
    exact Finset.empty_subset _
  · rw [ite_eq_right h]
    intro e he
    rw [Finset.mem_singleton] at he
    subst he
    have e0 : decide (cc5DilutionRungEdge x y t c ∈ M0.val) = false := by
      cases hd : decide (cc5DilutionRungEdge x y t c ∈ M0.val) <;> simp_all
    have e1 : decide (cc5DilutionRungEdge x y t c ∈ M1.val) = false := by
      cases hd : decide (cc5DilutionRungEdge x y t c ∈ M1.val) <;> simp_all
    have e2 : decide (cc5DilutionRungEdge x y t c ∈ M2.val) = false := by
      cases hd : decide (cc5DilutionRungEdge x y t c ∈ M2.val) <;> simp_all
    have n0 : cc5DilutionRungEdge x y t c ∉ M0.val :=
      of_decide_eq_false e0
    have n1 : cc5DilutionRungEdge x y t c ∉ M1.val :=
      of_decide_eq_false e1
    have n2 : cc5DilutionRungEdge x y t c ∉ M2.val :=
      of_decide_eq_false e2
    rw [Finset.mem_sdiff]
    refine ⟨cc5D5LRung_mem_charged_proved x y t c, ?_⟩
    simp only [Finset.mem_union, not_or]
    exact ⟨⟨n0, n1⟩, n2⟩

/-- The conditional rung image is contained in the rung singleton. -/
theorem d5g02RungImg_sub_singleton_proved (x y t : Nat)
    (M0 M1 M2 : Cubic.Matching.PerfectMatchingEdges (cc5DilutionGraph x y t))
    (c : Fin (cc5DilutionColumnCount x y t)) :
    d5g02RungImg_proved x y t M0 M1 M2 c ⊆
      {cc5DilutionRungEdge x y t c} := by
  unfold d5g02RungImg_proved
  split_ifs with h
  · exact Finset.empty_subset _
  · exact Finset.Subset.refl _

/-- Thin wrapper around the canonical rung correspondence: the exact rung count for
the extracted `w` bits is bounded by the charged uncovered card. This is the
literal `d5lRungUncov_le_card_proved` instantiation D5G-02 depends on; the
joint sum below reuses its membership core inside a disjoint union (the three
individual `≤ card` bounds alone cannot be added). -/
theorem d5g02RungCorrespondence_proved (x y t : Nat)
    [NeZero (cc5DilutionColumnCount x y t)]
    (M0 M1 M2 : Cubic.Matching.PerfectMatchingEdges (cc5DilutionGraph x y t))
    (c : Fin (cc5DilutionColumnCount x y t))
    (w0 w1 w2 : Bool)
    (h0 : w0 = decide (cc5DilutionRungEdge x y t c ∈ M0.val))
    (h1 : w1 = decide (cc5DilutionRungEdge x y t c ∈ M1.val))
    (h2 : w2 = decide (cc5DilutionRungEdge x y t c ∈ M2.val)) :
    d5lExactRung_proved w0 w1 w2 ≤
      ((cc5D5LChargedCol_proved x y t c) \
        (M0.val ∪ M1.val ∪ M2.val)).card :=
  D5LGlobalSummation.d5lRungUncov_le_card_proved x y t M0 M1 M2 c w0 w1 w2
    h0 h1 h2

/-! ## Missing disjointness: internal images vs the rung -/

/-- No side-A uncovered image edge is the rung: the rung owns a `.B`
endpoint while every vertex of an A-image edge carries tag `.A`. -/
theorem d5g02AUncov_ne_rung_proved (x y t : Nat)
    (M0 M1 M2 : Cubic.Matching.PerfectMatchingEdges (cc5DilutionGraph x y t))
    (c : Fin (cc5DilutionColumnCount x y t))
    (hk : cc5DilutionWord x y t c = .active)
    (e : Sym2 (CC5DilutionVertex x y t))
    (he : e ∈ d5gAUncovImg_proved x y t M0 M1 M2 c hk) :
    e ≠ cc5DilutionRungEdge x y t c := by
  intro hcon
  have hde : cc5DilutionRungEdge x y t c =
      s((⟨c, .A, cc5DilutionTerminal (cc5DilutionWord x y t c) .w⟩ :
        CC5DilutionVertex x y t),
        (⟨c, .B, cc5DilutionTerminal (cc5DilutionWord x y t c) .w⟩ :
        CC5DilutionVertex x y t)) := rfl
  have hBmem : (⟨c, .B, cc5DilutionTerminal (cc5DilutionWord x y t c) .w⟩ :
      CC5DilutionVertex x y t) ∈ cc5DilutionRungEdge x y t c := by
    rw [hde]
    exact Sym2.mem_iff.mpr (Or.inr rfl)
  rw [← hcon] at hBmem
  have htag := d5gAImg_side_proved x y t c hk
    (d5gAUncovIdx_proved x y t M0 M1 M2 c hk) e he _ hBmem
  simp at htag

/-- No side-B uncovered image edge is the rung (mirror). -/
theorem d5g02BUncov_ne_rung_proved (x y t : Nat)
    (M0 M1 M2 : Cubic.Matching.PerfectMatchingEdges (cc5DilutionGraph x y t))
    (c : Fin (cc5DilutionColumnCount x y t))
    (hk : cc5DilutionWord x y t c = .active)
    (e : Sym2 (CC5DilutionVertex x y t))
    (he : e ∈ d5gBUncovImg_proved x y t M0 M1 M2 c hk) :
    e ≠ cc5DilutionRungEdge x y t c := by
  intro hcon
  have hde : cc5DilutionRungEdge x y t c =
      s((⟨c, .A, cc5DilutionTerminal (cc5DilutionWord x y t c) .w⟩ :
        CC5DilutionVertex x y t),
        (⟨c, .B, cc5DilutionTerminal (cc5DilutionWord x y t c) .w⟩ :
        CC5DilutionVertex x y t)) := rfl
  have hAmem : (⟨c, .A, cc5DilutionTerminal (cc5DilutionWord x y t c) .w⟩ :
      CC5DilutionVertex x y t) ∈ cc5DilutionRungEdge x y t c := by
    rw [hde]
    exact Sym2.mem_iff.mpr (Or.inl rfl)
  rw [← hcon] at hAmem
  have htag := d5gBImg_side_proved x y t c hk
    (d5gBUncovIdx_proved x y t M0 M1 M2 c hk) e he _ hAmem
  simp at htag

/-- Finset form: side-A uncovered image vs the rung singleton. -/
theorem d5g02AUncov_disjoint_rung_proved (x y t : Nat)
    (M0 M1 M2 : Cubic.Matching.PerfectMatchingEdges (cc5DilutionGraph x y t))
    (c : Fin (cc5DilutionColumnCount x y t))
    (hk : cc5DilutionWord x y t c = .active) :
    Disjoint (d5gAUncovImg_proved x y t M0 M1 M2 c hk)
      {cc5DilutionRungEdge x y t c} := by
  rw [Finset.disjoint_left]
  intro e heA heS
  rw [Finset.mem_singleton] at heS
  exact d5g02AUncov_ne_rung_proved x y t M0 M1 M2 c hk e heA heS

/-- Finset form: side-B uncovered image vs the rung singleton. -/
theorem d5g02BUncov_disjoint_rung_proved (x y t : Nat)
    (M0 M1 M2 : Cubic.Matching.PerfectMatchingEdges (cc5DilutionGraph x y t))
    (c : Fin (cc5DilutionColumnCount x y t))
    (hk : cc5DilutionWord x y t c = .active) :
    Disjoint (d5gBUncovImg_proved x y t M0 M1 M2 c hk)
      {cc5DilutionRungEdge x y t c} := by
  rw [Finset.disjoint_left]
  intro e heB heS
  rw [Finset.mem_singleton] at heS
  exact d5g02BUncov_ne_rung_proved x y t M0 M1 M2 c hk e heB heS

/-! ## Lane vs internal images (from the 01L seam-side disjointness) -/

/-- Side-A uncovered image as a subset of its internal side image. -/
theorem d5g02AUncov_subset_internal_proved (x y t : Nat)
    (M0 M1 M2 : Cubic.Matching.PerfectMatchingEdges (cc5DilutionGraph x y t))
    (c : Fin (cc5DilutionColumnCount x y t))
    (hk : cc5DilutionWord x y t c = .active) :
    d5gAUncovImg_proved x y t M0 M1 M2 c hk ⊆
      cc5D5LInternalSide_proved x y t c .A :=
  fun e he => d5gAUncovImg_internal_proved x y t M0 M1 M2 c hk e he

/-- Side-B uncovered image as a subset of its internal side image. -/
theorem d5g02BUncov_subset_internal_proved (x y t : Nat)
    (M0 M1 M2 : Cubic.Matching.PerfectMatchingEdges (cc5DilutionGraph x y t))
    (c : Fin (cc5DilutionColumnCount x y t))
    (hk : cc5DilutionWord x y t c = .active) :
    d5gBUncovImg_proved x y t M0 M1 M2 c hk ⊆
      cc5D5LInternalSide_proved x y t c .B :=
  fun e he => d5gBUncovImg_internal_proved x y t M0 M1 M2 c hk e he

/-- Lane uncovered image vs side-A uncovered image. -/
theorem d5g02LOut_disjoint_A_proved (x y t : Nat)
    [NeZero (cc5DilutionColumnCount x y t)]
    (hx : 0 < x) (ht : 0 < t)
    (M0 M1 M2 : Cubic.Matching.PerfectMatchingEdges (cc5DilutionGraph x y t))
    (c : Fin (cc5DilutionColumnCount x y t))
    (hk : cc5DilutionWord x y t c = .active) :
    Disjoint (d5gLOutUncovImg_proved x y t M0 M1 M2 c)
      (d5gAUncovImg_proved x y t M0 M1 M2 c hk) := by
  rw [Finset.disjoint_left]
  intro e heL heA
  have hI : e ∈ cc5D5LInternalSide_proved x y t c .A :=
    d5gAUncovImg_internal_proved x y t M0 M1 M2 c hk e heA
  exact (Finset.disjoint_left.mp
    (d5gLOutUncov_disjoint_internal_proved x y t hx ht M0 M1 M2 c .A) heL) hI

/-- Lane uncovered image vs side-B uncovered image. -/
theorem d5g02LOut_disjoint_B_proved (x y t : Nat)
    [NeZero (cc5DilutionColumnCount x y t)]
    (hx : 0 < x) (ht : 0 < t)
    (M0 M1 M2 : Cubic.Matching.PerfectMatchingEdges (cc5DilutionGraph x y t))
    (c : Fin (cc5DilutionColumnCount x y t))
    (hk : cc5DilutionWord x y t c = .active) :
    Disjoint (d5gLOutUncovImg_proved x y t M0 M1 M2 c)
      (d5gBUncovImg_proved x y t M0 M1 M2 c hk) := by
  rw [Finset.disjoint_left]
  intro e heL heB
  have hI : e ∈ cc5D5LInternalSide_proved x y t c .B :=
    d5gBUncovImg_internal_proved x y t M0 M1 M2 c hk e heB
  exact (Finset.disjoint_left.mp
    (d5gLOutUncov_disjoint_internal_proved x y t hx ht M0 M1 M2 c .B) heL) hI

/-! ## Four-way exact-count domination -/

/-- Joint exact-count bound: the two exact internal counts plus the exact
rung and lane counts fit disjointly inside the charged uncovered edges at
`c`. This is the per-column fact D5G-02 contributes: the individual
`≤ card` bounds (`d5gABUncov_le_charged_proved`,
`d5gLLaneUncov_le_charged_proved`, `d5g02RungCorrespondence_proved`) cannot be added,
so the four images are united disjointly first. -/
theorem d5g02ExactSum_le_card_proved (x y t : Nat)
    [NeZero (cc5DilutionColumnCount x y t)]
    (hx : 0 < x) (ht : 0 < t)
    (M0 M1 M2 : Cubic.Matching.PerfectMatchingEdges (cc5DilutionGraph x y t))
    (c : Fin (cc5DilutionColumnCount x y t))
    (hk : cc5DilutionWord x y t c = .active)
    (T : D5LColMasks_proved)
    (hA0 : T.a0 = d5lAMask_proved x y t M0 c)
    (hA1 : T.a1 = d5lAMask_proved x y t M1 c)
    (hA2 : T.a2 = d5lAMask_proved x y t M2 c)
    (hB0 : T.b0 = d5lBMask_proved x y t M0 c)
    (hB1 : T.b1 = d5lBMask_proved x y t M1 c)
    (hB2 : T.b2 = d5lBMask_proved x y t M2 c)
    (hW0 : d5lWBit_proved T.a0 = decide (cc5DilutionRungEdge x y t c ∈ M0.val))
    (hW1 : d5lWBit_proved T.a1 = decide (cc5DilutionRungEdge x y t c ∈ M1.val))
    (hW2 : d5lWBit_proved T.a2 = decide (cc5DilutionRungEdge x y t c ∈ M2.val)) :
    d5lExactInternal_proved (d5lABits_proved x y t M0 c hk)
        (d5lABits_proved x y t M1 c hk) (d5lABits_proved x y t M2 c hk) +
      (d5lExactInternal_proved (d5lBBits_proved x y t M0 c hk)
        (d5lBBits_proved x y t M1 c hk)
        (d5lBBits_proved x y t M2 c hk) +
      (d5lExactRung_proved (d5lWBit_proved T.a0) (d5lWBit_proved T.a1)
        (d5lWBit_proved T.a2) +
        connectorCost (((outputLane4 T.a0 T.b0).toNat +
          16 * (outputLane4 T.a1 T.b1).toNat +
          256 * (outputLane4 T.a2 T.b2).toNat).toUInt32))) ≤
      ((cc5D5LChargedCol_proved x y t c) \
        (M0.val ∪ M1.val ∪ M2.val)).card := by
  have hcardA := d5gAUncovImg_card_proved x y t hx ht M0 M1 M2 c hk
  have hcardB := d5gBUncovImg_card_proved x y t hx ht M0 M1 M2 c hk
  have hcardL := d5gLLaneExact_T_proved x y t hx ht M0 M1 M2 c T
    hA0 hA1 hA2 hB0 hB1 hB2
  have hcardR := (d5g02RungImg_card_proved x y t M0 M1 M2 c _ _ _
    hW0 hW1 hW2).symm
  have dAB := d5gABUncovImg_disjoint_proved x y t M0 M1 M2 M0 M1 M2 c hk
  have dLA := d5g02LOut_disjoint_A_proved x y t hx ht M0 M1 M2 c hk
  have dLB := d5g02LOut_disjoint_B_proved x y t hx ht M0 M1 M2 c hk
  have dAR : Disjoint (d5gAUncovImg_proved x y t M0 M1 M2 c hk)
      (d5g02RungImg_proved x y t M0 M1 M2 c) := by
    rw [Finset.disjoint_left]
    intro e heA heR
    have heS : e ∈ ({cc5DilutionRungEdge x y t c} :
        Finset (Sym2 (CC5DilutionVertex x y t))) :=
      d5g02RungImg_sub_singleton_proved x y t M0 M1 M2 c heR
    exact (Finset.disjoint_left.mp
      (d5g02AUncov_disjoint_rung_proved x y t M0 M1 M2 c hk) heA) heS
  have dBR : Disjoint (d5gBUncovImg_proved x y t M0 M1 M2 c hk)
      (d5g02RungImg_proved x y t M0 M1 M2 c) := by
    rw [Finset.disjoint_left]
    intro e heB heR
    have heS : e ∈ ({cc5DilutionRungEdge x y t c} :
        Finset (Sym2 (CC5DilutionVertex x y t))) :=
      d5g02RungImg_sub_singleton_proved x y t M0 M1 M2 c heR
    exact (Finset.disjoint_left.mp
      (d5g02BUncov_disjoint_rung_proved x y t M0 M1 M2 c hk) heB) heS
  have dLR : Disjoint (d5gLOutUncovImg_proved x y t M0 M1 M2 c)
      (d5g02RungImg_proved x y t M0 M1 M2 c) := by
    rw [Finset.disjoint_left]
    intro e heL heR
    have heS : e ∈ ({cc5DilutionRungEdge x y t c} :
        Finset (Sym2 (CC5DilutionVertex x y t))) :=
      d5g02RungImg_sub_singleton_proved x y t M0 M1 M2 c heR
    exact (Finset.disjoint_left.mp
      (d5gLOutUncov_disjoint_rung_proved x y t hx ht M0 M1 M2 c) heL) heS
  have dRL : Disjoint (d5g02RungImg_proved x y t M0 M1 M2 c)
      (d5gLOutUncovImg_proved x y t M0 M1 M2 c) := dLR.symm
  have dBL : Disjoint (d5gBUncovImg_proved x y t M0 M1 M2 c hk)
      (d5gLOutUncovImg_proved x y t M0 M1 M2 c) :=
    (d5g02LOut_disjoint_B_proved x y t hx ht M0 M1 M2 c hk).symm
  have dB_RL : Disjoint (d5gBUncovImg_proved x y t M0 M1 M2 c hk)
      ((d5g02RungImg_proved x y t M0 M1 M2 c) ∪
        (d5gLOutUncovImg_proved x y t M0 M1 M2 c)) := by
    rw [Finset.disjoint_left]
    intro e heB heU
    rw [Finset.mem_union] at heU
    rcases heU with heR | heL
    · exact absurd heR ((Finset.disjoint_left.mp dBR) heB)
    · exact absurd heL ((Finset.disjoint_left.mp dBL) heB)
  have dAL : Disjoint (d5gAUncovImg_proved x y t M0 M1 M2 c hk)
      (d5gLOutUncovImg_proved x y t M0 M1 M2 c) :=
    (d5g02LOut_disjoint_A_proved x y t hx ht M0 M1 M2 c hk).symm
  have dA_rest : Disjoint (d5gAUncovImg_proved x y t M0 M1 M2 c hk)
      ((d5gBUncovImg_proved x y t M0 M1 M2 c hk) ∪
        ((d5g02RungImg_proved x y t M0 M1 M2 c) ∪
          (d5gLOutUncovImg_proved x y t M0 M1 M2 c))) := by
    rw [Finset.disjoint_left]
    intro e heA heU
    rw [Finset.mem_union] at heU
    rcases heU with heB | heRL
    · exact absurd heB ((Finset.disjoint_left.mp dAB) heA)
    · rw [Finset.mem_union] at heRL
      rcases heRL with heR | heL
      · exact absurd heR ((Finset.disjoint_left.mp dAR) heA)
      · exact absurd heL ((Finset.disjoint_left.mp dAL) heA)
  have hU : ((d5gAUncovImg_proved x y t M0 M1 M2 c hk) ∪
      ((d5gBUncovImg_proved x y t M0 M1 M2 c hk) ∪
        ((d5g02RungImg_proved x y t M0 M1 M2 c) ∪
          (d5gLOutUncovImg_proved x y t M0 M1 M2 c)))).card =
      (d5gAUncovImg_proved x y t M0 M1 M2 c hk).card +
        ((d5gBUncovImg_proved x y t M0 M1 M2 c hk).card +
        ((d5g02RungImg_proved x y t M0 M1 M2 c).card +
          (d5gLOutUncovImg_proved x y t M0 M1 M2 c).card)) := by
    rw [Finset.card_union_of_disjoint dA_rest,
      Finset.card_union_of_disjoint dB_RL,
      Finset.card_union_of_disjoint dRL]
  have hS : (d5gAUncovImg_proved x y t M0 M1 M2 c hk) ∪
      ((d5gBUncovImg_proved x y t M0 M1 M2 c hk) ∪
        ((d5g02RungImg_proved x y t M0 M1 M2 c) ∪
          (d5gLOutUncovImg_proved x y t M0 M1 M2 c))) ⊆
      (cc5D5LChargedCol_proved x y t c) \ (M0.val ∪ M1.val ∪ M2.val) :=
    Finset.union_subset
      (d5gAUncovImg_subset_charged_proved x y t M0 M1 M2 c hk)
      (Finset.union_subset
        (d5gBUncovImg_subset_charged_proved x y t M0 M1 M2 c hk)
        (Finset.union_subset
          (d5g02RungImg_subset_charged_proved x y t M0 M1 M2 c)
          (d5gLOutUncovImg_subset_charged_proved x y t M0 M1 M2 c)))
  rw [← hcardA, ← hcardB, hcardR, hcardL, ← hU]
  exact Finset.card_le_card hS

/-! ## Per-column charge domination for the extracted state -/

/-- Index-level charge domination: for the extracted column state `T` (mask
table witnesses plus semantic edge-bit identities), the finite charge is
bounded by the charged uncovered card. Uses the canonical
`d5lColCharge_le_exact_proved` for the finite decomposition and
`d5g02ExactSum_le_card_proved` for the exact-count-to-card correspondence. -/
theorem d5g02ColCharge_le_charged_proved (x y t : Nat)
    [NeZero (cc5DilutionColumnCount x y t)]
    (hx : 0 < x) (ht : 0 < t)
    (M0 M1 M2 : Cubic.Matching.PerfectMatchingEdges (cc5DilutionGraph x y t))
    (c : Fin (cc5DilutionColumnCount x y t))
    (hk : cc5DilutionWord x y t c = .active)
    (T : D5LColMasks_proved)
    (iA0 iA1 iA2 iB0 iB1 iB2 : Fin 146)
    (hA0 : T.a0 = certMatchingMasks.getD iA0.val 0)
    (hA1 : T.a1 = certMatchingMasks.getD iA1.val 0)
    (hA2 : T.a2 = certMatchingMasks.getD iA2.val 0)
    (hB0 : T.b0 = certMatchingMasks.getD iB0.val 0)
    (hB1 : T.b1 = certMatchingMasks.getD iB1.val 0)
    (hB2 : T.b2 = certMatchingMasks.getD iB2.val 0)
    (gA0 : d5lABits_proved x y t M0 c hk = certMatchingEdgeBits.getD iA0.val 0)
    (gA1 : d5lABits_proved x y t M1 c hk = certMatchingEdgeBits.getD iA1.val 0)
    (gA2 : d5lABits_proved x y t M2 c hk = certMatchingEdgeBits.getD iA2.val 0)
    (gB0 : d5lBBits_proved x y t M0 c hk = certMatchingEdgeBits.getD iB0.val 0)
    (gB1 : d5lBBits_proved x y t M1 c hk = certMatchingEdgeBits.getD iB1.val 0)
    (gB2 : d5lBBits_proved x y t M2 c hk = certMatchingEdgeBits.getD iB2.val 0)
    (hP0 : T.a0 = d5lAMask_proved x y t M0 c)
    (hP1 : T.a1 = d5lAMask_proved x y t M1 c)
    (hP2 : T.a2 = d5lAMask_proved x y t M2 c)
    (hP3 : T.b0 = d5lBMask_proved x y t M0 c)
    (hP4 : T.b1 = d5lBMask_proved x y t M1 c)
    (hP5 : T.b2 = d5lBMask_proved x y t M2 c)
    (hW0 : d5lWBit_proved T.a0 = decide (cc5DilutionRungEdge x y t c ∈ M0.val))
    (hW1 : d5lWBit_proved T.a1 = decide (cc5DilutionRungEdge x y t c ∈ M1.val))
    (hW2 : d5lWBit_proved T.a2 = decide (cc5DilutionRungEdge x y t c ∈ M2.val)) :
    d5lColCharge_proved T ≤
      ((cc5D5LChargedCol_proved x y t c) \
        (M0.val ∪ M1.val ∪ M2.val)).card := by
  have hle := D5LGlobalSummation.d5lColCharge_le_exact_proved T
    iA0 iA1 iA2 iB0 iB1 iB2
    (d5lABits_proved x y t M0 c hk) (d5lABits_proved x y t M1 c hk)
    (d5lABits_proved x y t M2 c hk) (d5lBBits_proved x y t M0 c hk)
    (d5lBBits_proved x y t M1 c hk) (d5lBBits_proved x y t M2 c hk)
    hA0 hA1 hA2 hB0 hB1 hB2 gA0 gA1 gA2 gB0 gB1 gB2
  have hsum := d5g02ExactSum_le_card_proved x y t hx ht M0 M1 M2 c hk T
    hP0 hP1 hP2 hP3 hP4 hP5 hW0 hW1 hW2
  omega

/-- Extract-shaped charge domination: the same bound, but taking the exact
finite-charge decomposition (the `d5lThreeCol_extract_proved` conclusion
shape) as a hypothesis instead of raw table indices. This is the form D5G-03
feeds per block column. -/
theorem d5g02ColCharge_of_extract_proved (x y t : Nat)
    [NeZero (cc5DilutionColumnCount x y t)]
    (hx : 0 < x) (ht : 0 < t)
    (M0 M1 M2 : Cubic.Matching.PerfectMatchingEdges (cc5DilutionGraph x y t))
    (c : Fin (cc5DilutionColumnCount x y t))
    (hk : cc5DilutionWord x y t c = .active)
    (T : D5LColMasks_proved)
    (hP0 : T.a0 = d5lAMask_proved x y t M0 c)
    (hP1 : T.a1 = d5lAMask_proved x y t M1 c)
    (hP2 : T.a2 = d5lAMask_proved x y t M2 c)
    (hP3 : T.b0 = d5lBMask_proved x y t M0 c)
    (hP4 : T.b1 = d5lBMask_proved x y t M1 c)
    (hP5 : T.b2 = d5lBMask_proved x y t M2 c)
    (hW0 : d5lWBit_proved T.a0 = decide (cc5DilutionRungEdge x y t c ∈ M0.val))
    (hW1 : d5lWBit_proved T.a1 = decide (cc5DilutionRungEdge x y t c ∈ M1.val))
    (hW2 : d5lWBit_proved T.a2 = decide (cc5DilutionRungEdge x y t c ∈ M2.val))
    (hexact : d5lColCharge_proved T ≤
      d5lExactInternal_proved (d5lABits_proved x y t M0 c hk)
        (d5lABits_proved x y t M1 c hk) (d5lABits_proved x y t M2 c hk) +
      (d5lExactInternal_proved (d5lBBits_proved x y t M0 c hk)
        (d5lBBits_proved x y t M1 c hk)
        (d5lBBits_proved x y t M2 c hk) +
      (d5lExactRung_proved (d5lWBit_proved T.a0) (d5lWBit_proved T.a1)
        (d5lWBit_proved T.a2) +
        connectorCost (((outputLane4 T.a0 T.b0).toNat +
          16 * (outputLane4 T.a1 T.b1).toNat +
          256 * (outputLane4 T.a2 T.b2).toNat).toUInt32)))) :
    d5lColCharge_proved T ≤
      ((cc5D5LChargedCol_proved x y t c) \
        (M0.val ∪ M1.val ∪ M2.val)).card := by
  have hsum := d5g02ExactSum_le_card_proved x y t hx ht M0 M1 M2 c hk T
    hP0 hP1 hP2 hP3 hP4 hP5 hW0 hW1 hW2
  omega

/-! ## `hcharge` discharge in `Tfam` shape -/

/-- `hcharge` discharge: from per-block-column projections (same binder shape
as the `hproj` premise of
`D5LGlobalSummation.cc5DilutionGraph_uncovered_lower_proved`), per-column
`w`-bit identities, and per-column exact decompositions (the
`d5lThreeCol_extract_proved` conclusion shape, supplied by D5G-03 at each
active block column), conclude exactly the `hcharge` premise of the
conditional global summation. D5G-03 provides `Tfam`/`hproj`/`hexactFam`/
`hwFam`; D5G-04B provides `hunits`; D5G-05 feeds all four into the
conditional theorem. -/
theorem d5g02Hcharge_proved (x y t : Nat)
    [NeZero (cc5DilutionColumnCount x y t)]
    (hx : 0 < x) (ht : 0 < t)
    (M0 M1 M2 : Cubic.Matching.PerfectMatchingEdges (cc5DilutionGraph x y t))
    (Tfam : (b : Nat) → b < t * x → Fin 4 → D5LColMasks_proved)
    (hproj : ∀ (b : Nat) (hb : b < t * x) (r : Fin 4),
      (Tfam b hb r).a0 =
        d5lAMask_proved x y t M0
          (D5LGlobalSummation.d5lBlockCol_proved x y t b r.val hb r.isLt) ∧
      (Tfam b hb r).a1 =
        d5lAMask_proved x y t M1
          (D5LGlobalSummation.d5lBlockCol_proved x y t b r.val hb r.isLt) ∧
      (Tfam b hb r).a2 =
        d5lAMask_proved x y t M2
          (D5LGlobalSummation.d5lBlockCol_proved x y t b r.val hb r.isLt) ∧
      (Tfam b hb r).b0 =
        d5lBMask_proved x y t M0
          (D5LGlobalSummation.d5lBlockCol_proved x y t b r.val hb r.isLt) ∧
      (Tfam b hb r).b1 =
        d5lBMask_proved x y t M1
          (D5LGlobalSummation.d5lBlockCol_proved x y t b r.val hb r.isLt) ∧
      (Tfam b hb r).b2 =
        d5lBMask_proved x y t M2
          (D5LGlobalSummation.d5lBlockCol_proved x y t b r.val hb r.isLt))
    (hwFam : ∀ (b : Nat) (hb : b < t * x) (r : Fin 4),
      d5lWBit_proved (Tfam b hb r).a0 =
        decide (cc5DilutionRungEdge x y t
          (D5LGlobalSummation.d5lBlockCol_proved x y t b r.val hb r.isLt) ∈
          M0.val) ∧
      d5lWBit_proved (Tfam b hb r).a1 =
        decide (cc5DilutionRungEdge x y t
          (D5LGlobalSummation.d5lBlockCol_proved x y t b r.val hb r.isLt) ∈
          M1.val) ∧
      d5lWBit_proved (Tfam b hb r).a2 =
        decide (cc5DilutionRungEdge x y t
          (D5LGlobalSummation.d5lBlockCol_proved x y t b r.val hb r.isLt) ∈
          M2.val))
    (hexactFam : ∀ (b : Nat) (hb : b < t * x) (r : Fin 4),
      d5lColCharge_proved (Tfam b hb r) ≤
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
        (d5lExactRung_proved (d5lWBit_proved (Tfam b hb r).a0)
          (d5lWBit_proved (Tfam b hb r).a1)
          (d5lWBit_proved (Tfam b hb r).a2) +
          connectorCost (((outputLane4 (Tfam b hb r).a0 (Tfam b hb r).b0).toNat +
            16 * (outputLane4 (Tfam b hb r).a1 (Tfam b hb r).b1).toNat +
            256 * (outputLane4 (Tfam b hb r).a2
              (Tfam b hb r).b2).toNat).toUInt32)))) :
    ∀ (b : Nat) (hb : b < t * x) (r : Fin 4),
      d5lColCharge_proved (Tfam b hb r) ≤
        ((cc5D5LChargedCol_proved x y t
          (D5LGlobalSummation.d5lBlockCol_proved x y t b r.val hb r.isLt)) \
          (M0.val ∪ M1.val ∪ M2.val)).card := by
  intro b hb r
  obtain ⟨p0, p1, p2, p3, p4, p5⟩ := hproj b hb r
  obtain ⟨w0, w1, w2⟩ := hwFam b hb r
  exact d5g02ColCharge_of_extract_proved x y t hx ht M0 M1 M2 _ _ (Tfam b hb r)
    p0 p1 p2 p3 p4 p5 w0 w1 w2 (hexactFam b hb r)


















end SnarkBounds
