module
public import Cubic.CyclicParts.Basic

@[expose] public section

/-!
# Counting helpers for vertex sets with one outside neighbour per vertex

Leaf module with three helpers used by the shortest-cycle cut and the vertex-transitive
cyclic-connectivity proofs:

* `card_edgeBoundary_eq_card_of_unique_outside`: if every vertex of `A` has exactly one neighbour
  outside `A`, then `|δA| = |A|`;
* `exists_unique_outside_of_card`: a vertex with one neighbour outside `A` has a unique one;
* `length_le_card_of_isCycle_of_support_subset`: a cycle inside `A` has length at most `|A|`.
-/

namespace SimpleGraph

open Finset

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- If each vertex of `A` has exactly one neighbour outside `A`, then `|δA| = |A|`. -/
theorem card_edgeBoundary_eq_card_of_unique_outside (G : SimpleGraph V) [DecidableRel G.Adj]
    (A : Finset V) (h : ∀ y ∈ A, ∃! w, w ∉ A ∧ G.Adj y w) :
    (edgeBoundary G A).card = A.card := by
  symm
  refine Finset.card_bij (fun y hy => s(y, (h y hy).exists.choose)) ?_ ?_ ?_
  · intro y hy
    have hspec := (h y hy).exists.choose_spec
    exact (mem_edgeBoundary_mk G A y _).2 ⟨hspec.2, Or.inl ⟨hy, hspec.1⟩⟩
  · intro y₁ h₁ y₂ h₂ heq
    have hw₂ := (h y₂ h₂).exists.choose_spec
    rcases Sym2.eq_iff.1 heq with ⟨e, -⟩ | ⟨e, -⟩
    · exact e
    · exact (hw₂.1 (e ▸ h₁)).elim
  · intro e he
    unfold edgeBoundary at he
    obtain ⟨hE, u, hu, w, hw, rfl⟩ := Finset.mem_filter.1 he
    have hadj : G.Adj u w := by simpa using hE
    refine ⟨u, hu, ?_⟩
    have hwu : (h u hu).exists.choose = w :=
      (h u hu).unique (h u hu).exists.choose_spec ⟨hw, hadj⟩
    rw [hwu]

/-- A vertex with exactly one neighbour outside `A` is the unique outside neighbour. -/
theorem exists_unique_outside_of_card (G : SimpleGraph V) [DecidableRel G.Adj] (A : Finset V)
    (y : V) (hc : ((G.neighborFinset y).filter (fun w => w ∉ A)).card = 1) :
    ∃! w, w ∉ A ∧ G.Adj y w := by
  obtain ⟨a, ha⟩ := Finset.card_eq_one.1 hc
  have hmem : ∀ w, (w ∉ A ∧ G.Adj y w) ↔ w = a := by
    intro w
    have := Finset.ext_iff.1 ha w
    simp only [Finset.mem_filter, SimpleGraph.mem_neighborFinset, Finset.mem_singleton] at this
    rw [and_comm]
    exact this
  exact ⟨a, (hmem a).2 rfl, fun w hw => (hmem w).1 hw⟩

omit [Fintype V] in
/-- A cycle whose vertices all lie in `A` has length at most `|A|`. -/
theorem length_le_card_of_isCycle_of_support_subset {G : SimpleGraph V} {v : V} {A : Finset V}
    (q : G.Walk v v) (hq : q.IsCycle) (hS : ∀ w ∈ q.support, w ∈ A) : q.length ≤ A.card := by
  classical
  have hlen : q.support.tail.length = q.length := by simp
  rw [← hlen, ← List.toFinset_card_of_nodup hq.support_nodup]
  apply Finset.card_le_card
  intro w hw
  rw [List.mem_toFinset] at hw
  exact hS w (List.mem_of_mem_tail hw)

end SimpleGraph
