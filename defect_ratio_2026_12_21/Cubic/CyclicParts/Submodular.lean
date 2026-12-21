module
public import Cubic.Basic

@[expose] public section

/-! Submodularity of the edge boundary of finite vertex sets in a simple graph.

For `X Y : Finset V`, with `δX = edgeBoundary G X`:
* `|δ(X ∩ Y)| + |δ(X ∪ Y)| ≤ |δX| + |δY|`;
* `|δ(X ∖ Y)| + |δ(Y ∖ X)| ≤ |δX| + |δY|`.

Both are proved by comparing the two sides edge by edge: an edge `s(a, b)` lies in `δZ` exactly
when its endpoints are on different sides of `Z`, and the case split on the four memberships
`a ∈ X`, `b ∈ X`, `a ∈ Y`, `b ∈ Y` gives the local inequality. -/

namespace SimpleGraph

open Finset

variable {V : Type*} [Fintype V] [DecidableEq V]

omit [Fintype V] [DecidableEq V] in
/-- An edge `s(a, b)` leaves `Z` exactly when one endpoint is in `Z` and the other is not. -/
lemma exists_mem_edge_iff_separates (Z : Finset V) (a b : V) :
    (∃ u ∈ Z, ∃ w ∉ Z, s(a, b) = s(u, w)) ↔ (a ∈ Z ∧ b ∉ Z) ∨ (b ∈ Z ∧ a ∉ Z) := by
  constructor
  · rintro ⟨u, hu, w, hw, h⟩
    rcases Sym2.eq_iff.mp h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact Or.inl ⟨hu, hw⟩
    · exact Or.inr ⟨hu, hw⟩
  · rintro (⟨ha, hb⟩ | ⟨hb, ha⟩)
    · exact ⟨a, ha, b, hb, rfl⟩
    · exact ⟨b, hb, a, ha, Sym2.eq_swap⟩

/-- The edge boundary as a sum over the edges of `G`: each edge contributes one if it leaves `Z`. -/
lemma card_edgeBoundary_eq_sum (G : SimpleGraph V) [DecidableRel G.Adj] (Z : Finset V) :
    (edgeBoundary G Z).card =
      ∑ e ∈ G.edgeFinset, if (∃ u ∈ Z, ∃ w ∉ Z, e = s(u, w)) then 1 else 0 := by
  unfold edgeBoundary
  rw [Finset.card_filter]

/-- Submodularity of the edge boundary under intersection and union. -/
theorem card_edgeBoundary_inter_add_card_edgeBoundary_union_le (G : SimpleGraph V)
    [DecidableRel G.Adj] (X Y : Finset V) :
    (edgeBoundary G (X ∩ Y)).card + (edgeBoundary G (X ∪ Y)).card ≤
      (edgeBoundary G X).card + (edgeBoundary G Y).card := by
  rw [card_edgeBoundary_eq_sum, card_edgeBoundary_eq_sum, card_edgeBoundary_eq_sum,
    card_edgeBoundary_eq_sum, ← sum_add_distrib, ← sum_add_distrib]
  apply sum_le_sum
  intro e he
  induction e using Sym2.ind with
  | h a b =>
    simp only [exists_mem_edge_iff_separates]
    simp only [mem_inter, mem_union]
    by_cases ha : a ∈ X <;> by_cases hb : b ∈ X <;> by_cases hc : a ∈ Y <;>
      by_cases hd : b ∈ Y <;> simp [ha, hb, hc, hd]

/-- Submodularity of the edge boundary under set difference, in both orders. -/
theorem card_edgeBoundary_sdiff_add_card_edgeBoundary_sdiff_le (G : SimpleGraph V)
    [DecidableRel G.Adj] (X Y : Finset V) :
    (edgeBoundary G (X \ Y)).card + (edgeBoundary G (Y \ X)).card ≤
      (edgeBoundary G X).card + (edgeBoundary G Y).card := by
  rw [card_edgeBoundary_eq_sum, card_edgeBoundary_eq_sum, card_edgeBoundary_eq_sum,
    card_edgeBoundary_eq_sum, ← sum_add_distrib, ← sum_add_distrib]
  apply sum_le_sum
  intro e he
  induction e using Sym2.ind with
  | h a b =>
    simp only [exists_mem_edge_iff_separates]
    simp only [mem_sdiff]
    by_cases ha : a ∈ X <;> by_cases hb : b ∈ X <;> by_cases hc : a ∈ Y <;>
      by_cases hd : b ∈ Y <;> simp [ha, hb, hc, hd]

end SimpleGraph
