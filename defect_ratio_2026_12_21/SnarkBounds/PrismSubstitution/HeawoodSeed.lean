module

public import SnarkBounds.PrismSubstitution.Seeds
public import SnarkBounds.MatchingFamilies
public import SnarkBounds.Conjectures
public import Mathlib.Combinatorics.SimpleGraph.Girth

@[expose] public section

open Finset SimpleGraph

namespace SnarkBounds.PrismSubstitution

/-- The Heawood graph: the 14-cycle with the chords `i, i + 5` for even `i`. -/
def heawoodGraph : SimpleGraph (Fin 14) :=
  SimpleGraph.fromRel fun u v =>
    v.val = (u.val + 1) % 14 ∨ (u.val % 2 = 0 ∧ v.val = (u.val + 5) % 14)

instance heawoodGraphDecidableAdj : DecidableRel heawoodGraph.Adj := by
  unfold heawoodGraph
  infer_instance

theorem heawoodGraph_cubic : heawoodGraph.IsCubic := by
  intro v
  revert v
  decide +kernel

/-- The 21 edges, in the order used by the Boolean cut check. -/
def heawoodEdges : List (Fin 14 × Fin 14) :=
  [(0, 1), (1, 2), (2, 3), (3, 4), (4, 5), (5, 6), (6, 7), (7, 8), (8, 9), (9, 10), (10, 11), (11, 12), (12, 13), (13, 0), (0, 5), (2, 7), (4, 9), (6, 11), (8, 13), (10, 1), (12, 3)]

/-- Every two-colouring of the vertices that uses both colours cuts at least three edges. -/
private theorem heawood_bool_cut :
    ∀ b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 : Bool,
      (b0 || b1 || b2 || b3 || b4 || b5 || b6 || b7 || b8 || b9 || b10 || b11 || b12 || b13) = true →
      (b0 && b1 && b2 && b3 && b4 && b5 && b6 && b7 && b8 && b9 && b10 && b11 && b12 && b13) = false →
      3 ≤ [xor b0 b1, xor b1 b2, xor b2 b3, xor b3 b4, xor b4 b5, xor b5 b6, xor b6 b7, xor b7 b8, xor b8 b9, xor b9 b10, xor b10 b11, xor b11 b12, xor b12 b13, xor b13 b0, xor b0 b5, xor b2 b7, xor b4 b9, xor b6 b11, xor b8 b13, xor b10 b1, xor b12 b3].count true := by
  decide +kernel

theorem heawoodGraph_edgeBoundaryAtLeast_three :
    EdgeBoundaryAtLeast heawoodGraph 3 := by
  intro X hX hXc
  let b : Fin 14 → Bool := fun v => decide (v ∈ X)
  have hany : (b 0 || b 1 || b 2 || b 3 || b 4 || b 5 || b 6 || b 7 || b 8 || b 9 || b 10 || b 11 || b 12 || b 13) = true := by
    obtain ⟨x, hx⟩ := hX
    have hb : b x = true := decide_eq_true hx
    clear_value b
    fin_cases x <;> simp_all
  have hall : (b 0 && b 1 && b 2 && b 3 && b 4 && b 5 && b 6 && b 7 && b 8 && b 9 && b 10 && b 11 && b 12 && b 13) = false := by
    obtain ⟨x, hx⟩ := hXc
    have hb : b x = false := decide_eq_false (Finset.mem_sdiff.mp hx).2
    clear_value b
    fin_cases x <;> simp_all
  have hcount := heawood_bool_cut (b 0) (b 1) (b 2) (b 3) (b 4) (b 5) (b 6) (b 7) (b 8) (b 9) (b 10) (b 11) (b 12) (b 13) hany hall
  let crossing := heawoodEdges.filter fun e => xor (b e.1) (b e.2)
  have hlen : 3 ≤ crossing.length := by
    refine hcount.trans (le_of_eq ?_)
    change (heawoodEdges.map fun e => xor (b e.1) (b e.2)).count true = _
    rw [List.count_eq_countP, List.countP_map, List.countP_eq_length_filter]
    congr 1
  have hnodup : (crossing.map fun e => s(e.1, e.2)).Nodup := by
    have h : (heawoodEdges.map fun e => s(e.1, e.2)).Nodup := by decide +kernel
    exact h.sublist (List.filter_sublist.map _)
  have hsub : (crossing.map fun e => s(e.1, e.2)).toFinset ⊆
      SimpleGraph.edgeBoundary heawoodGraph X := by
    intro f hf
    obtain ⟨⟨u, v⟩, he, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hf)
    obtain ⟨hmem, hx⟩ := List.mem_filter.mp he
    have hadj : ∀ e ∈ heawoodEdges, heawoodGraph.Adj e.1 e.2 := by decide +kernel
    have huv := hadj _ hmem
    simp only [SimpleGraph.edgeBoundary, Finset.mem_filter, SimpleGraph.mem_edgeFinset,
      SimpleGraph.mem_edgeSet]
    refine ⟨huv, ?_⟩
    by_cases hu : u ∈ X
    · have hv : v ∉ X := by simpa [b, hu] using hx
      exact ⟨u, hu, v, hv, rfl⟩
    · have hv : v ∈ X := by simpa [b, hu] using hx
      exact ⟨v, hv, u, hu, Sym2.eq_swap⟩
  have hcard := Finset.card_le_card hsub
  rw [List.toFinset_card_of_nodup hnodup, List.length_map] at hcard
  omega

/-- The three colour classes of a proper 3-edge-colouring. -/
def heawoodColourList : Fin 3 → List (Sym2 (Fin 14))
  | 0 => [s(0, 1), s(2, 3), s(4, 5), s(6, 7), s(8, 9), s(10, 11), s(12, 13)]
  | 1 => [s(1, 2), s(3, 4), s(5, 6), s(7, 8), s(9, 10), s(11, 12), s(13, 0)]
  | 2 => [s(0, 5), s(2, 7), s(4, 9), s(6, 11), s(8, 13), s(10, 1), s(12, 3)]

theorem heawoodColourList_isPerfect (j : Fin 3) :
    Cubic.Matching.IsPerfectMatchingEdges heawoodGraph (heawoodColourList j).toFinset := by
  have hadj : ∀ j : Fin 3, ∀ e ∈ heawoodColourList j, e ∈ heawoodGraph.edgeSet := by
    decide +kernel
  have hone : ∀ (j : Fin 3) (v : Fin 14),
      ((heawoodColourList j).toFinset.filter fun e => v ∈ e).card = 1 := by
    decide +kernel
  refine ⟨fun e he => ?_, hone j⟩
  exact SimpleGraph.mem_edgeFinset.mpr (hadj j e (List.mem_toFinset.mp he))

def heawoodFamily : MatchingFamily heawoodGraph 3 := fun j =>
  ⟨(heawoodColourList j).toFinset, heawoodColourList_isPerfect j⟩

theorem heawoodFamily_union :
    familyUnion heawoodGraph 3 heawoodFamily = heawoodGraph.edgeFinset := by
  have hsub : familyUnion heawoodGraph 3 heawoodFamily ⊆ heawoodGraph.edgeFinset := by
    intro e he
    simp only [familyUnion, Finset.mem_biUnion, Finset.mem_univ, true_and] at he
    obtain ⟨j, hj⟩ := he
    exact (heawoodFamily j).property.1 hj
  have hunion : (familyUnion heawoodGraph 3 heawoodFamily).card = 21 := by
    decide +kernel
  have hedges : heawoodGraph.edgeFinset.card = 21 := by
    have h := heawoodGraph.sum_degrees_eq_twice_card_edges
    have hdeg : ∀ v : Fin 14, heawoodGraph.degree v = 3 := by
      decide +kernel
    simp only [hdeg, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at h
    omega
  exact Finset.eq_of_subset_of_card_le hsub (by omega)

theorem heawoodFamily_optimal :
    coveredBy heawoodGraph 3 heawoodFamily = maxCovered heawoodGraph 3 := by
  refine le_antisymm (coveredBy_le_maxCovered _ _ _) (Finset.sup_le fun F _ => ?_)
  unfold coveredBy
  rw [heawoodFamily_union]
  refine Finset.card_le_card fun e he => ?_
  simp only [familyUnion, Finset.mem_biUnion, Finset.mem_univ, true_and] at he
  obtain ⟨j, hj⟩ := he
  exact (F j).property.1 hj

theorem heawoodGraph_colouringDefect : colouringDefect heawoodGraph = 0 := by
  unfold colouringDefect
  rw [← heawoodFamily_optimal]
  unfold coveredBy
  rw [heawoodFamily_union, Nat.sub_self]

theorem heawoodFamily_covers_vertex_zero :
    ∀ e : heawoodGraph.edgeSet, (0 : Fin 14) ∈ e.val → ∃ j, e.val ∈ (heawoodFamily j).val := by
  intro e _
  have h : e.val ∈ familyUnion heawoodGraph 3 heawoodFamily := by
    rw [heawoodFamily_union]
    exact SimpleGraph.mem_edgeFinset.mpr e.property
  simpa only [familyUnion, Finset.mem_biUnion, Finset.mem_univ, true_and] using h

/-- The Heawood graph has no cycle of length less than five. -/
theorem heawoodGraph_egirth_ge_five : (5 : ℕ∞) ≤ heawoodGraph.egirth := by
  have hpar : ∀ a b : Fin 14, heawoodGraph.Adj a b → a.val % 2 ≠ b.val % 2 := by
    decide +kernel
  have h3 : ∀ a b c : Fin 14, heawoodGraph.Adj a b → heawoodGraph.Adj b c →
      ¬ heawoodGraph.Adj c a := by
    intro a b c hab hbc hca
    have := hpar _ _ hab
    have := hpar _ _ hbc
    have := hpar _ _ hca
    omega
  let nb : Fin 14 → Fin 3 → Fin 14 := fun a i =>
    if i = 0 then a + 1 else if i = 1 then a + 13
    else if a.val % 2 = 0 then a + 5 else a + 9
  have hnb : ∀ a b : Fin 14, heawoodGraph.Adj a b → ∃ i, b = nb a i := by
    decide +kernel
  have hfour : ∀ (a : Fin 14) (i j k : Fin 3),
      heawoodGraph.Adj (nb (nb (nb a i) j) k) a →
        a = nb (nb a i) j ∨ nb a i = nb (nb (nb a i) j) k := by
    decide +kernel
  have h4 : ∀ a b c d : Fin 14, heawoodGraph.Adj a b → heawoodGraph.Adj b c →
      heawoodGraph.Adj c d → heawoodGraph.Adj d a → a = c ∨ b = d := by
    intro a b c d hab hbc hcd hda
    obtain ⟨i, rfl⟩ := hnb _ _ hab
    obtain ⟨j, rfl⟩ := hnb _ _ hbc
    obtain ⟨k, rfl⟩ := hnb _ _ hcd
    exact hfour a i j k hda
  rw [SimpleGraph.le_egirth]
  intro v w hw
  have h3le := hw.three_le_length
  have hnodup := hw.support_nodup
  by_contra hlt
  have hlen : w.length < 5 := by exact_mod_cast not_le.mp hlt
  match w, hw, h3le, hnodup, hlen with
  | .cons hab (.cons hbc (.cons hca .nil)), _, _, _, _ => exact h3 _ _ _ hab hbc hca
  | .cons hab (.cons hbc (.cons hcd (.cons hda .nil))), _, _, hn, _ =>
      simp only [Walk.support_cons, Walk.support_nil, List.tail_cons, List.nodup_cons,
        List.mem_cons, List.not_mem_nil, or_false, not_or] at hn
      rcases h4 _ _ _ _ hab hbc hcd hda with h | h
      · exact hn.2.1.2 h.symm
      · exact hn.1.2.1 h
  | .cons _ (.cons _ (.cons _ (.cons _ (.cons _ _)))), _, _, _, h =>
      simp only [Walk.length_cons] at h
      omega

end SnarkBounds.PrismSubstitution
