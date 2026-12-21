module

public import Cubic.SmallCuts
public import Mathlib.Algebra.BigOperators.Group.Finset.Lemmas
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
public import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Boundary parity of even-degree graphs

The reusable degree-sum decomposition behind `SimpleGraph.cubic_degree_sum`, stated
without a cubicity hypothesis: the sum of the degrees over a finite shore `X`
equals twice the number of internal edges plus the number of boundary edges.
Summing even degrees therefore makes each boundary edge count even.

The degree-two instance (a 2-regular component crossing a shore) is an
application of `even_boundary_of_degree_two`, not a separate lemma.
-/

namespace SimpleGraph

open Finset

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- **Reusable even-degree degree-sum decomposition.**

For any finite simple graph and finite shore `X`, the degrees summed over `X`
split into internal edges counted twice and boundary edges counted once. This is
the general form of `SimpleGraph.cubic_degree_sum`: the cubic instance fixes
each summand at three, whereas here the summands are the actual degrees. -/
lemma sum_degree_eq_two_mul_internal_add_boundary
    (G : SimpleGraph V) [DecidableRel G.Adj] (X : Finset V) :
    (∑ v ∈ X, G.degree v) =
      2 * (internalEdges G X).card + (edgeBoundary G X).card := by
  classical
  have h_rew : (∑ v ∈ X, G.degree v) =
      ∑ v ∈ X, ∑ e ∈ G.edgeFinset, (if v ∈ e then 1 else 0) := by
    refine Finset.sum_congr rfl (fun v _ => ?_)
    have hcard : G.degree v = (G.edgeFinset.filter (fun e => v ∈ e)).card := by
      rw [← incident_card_eq_degree G v]
      rfl
    rw [hcard, Finset.card_filter]
  have h_comm : (∑ v ∈ X, ∑ e ∈ G.edgeFinset, (if v ∈ e then 1 else 0)) =
      ∑ e ∈ G.edgeFinset, ∑ v ∈ X, (if v ∈ e then 1 else 0) := Finset.sum_comm
  have h_each_edge : ∀ e ∈ G.edgeFinset, (∑ v ∈ X, (if v ∈ e then 1 else 0)) =
      (if e ∈ internalEdges G X then 2 else if e ∈ edgeBoundary G X then 1 else 0) := by
    intro e he
    exact edge_endpoints_in_set G e he X
  have h_eq : (∑ v ∈ X, G.degree v) = ∑ e ∈ G.edgeFinset,
      (if e ∈ internalEdges G X then 2 else if e ∈ edgeBoundary G X then 1 else 0) := by
    rw [h_rew, h_comm]
    exact Finset.sum_congr rfl h_each_edge
  have h_split : (∑ e ∈ G.edgeFinset,
      (if e ∈ internalEdges G X then 2 else if e ∈ edgeBoundary G X then 1 else 0)) =
      2 * (internalEdges G X).card + (edgeBoundary G X).card := by
    have h_disj := disjoint_internal_boundary G X
    have h_sum1 : ∑ e ∈ G.edgeFinset,
        (if e ∈ internalEdges G X then 2 else if e ∈ edgeBoundary G X then 1 else 0) =
        (∑ e ∈ internalEdges G X, 2) + (∑ e ∈ edgeBoundary G X, 1) +
        (∑ e ∈ G.edgeFinset \ (internalEdges G X ∪ edgeBoundary G X), 0) := by
      have h_part : G.edgeFinset = (internalEdges G X) ∪ (edgeBoundary G X) ∪
          (G.edgeFinset \ (internalEdges G X ∪ edgeBoundary G X)) := by
        ext e
        simp only [mem_union, mem_sdiff]
        constructor
        · intro he
          by_cases h : e ∈ internalEdges G X
          exact Or.inl (Or.inl h)
          by_cases h' : e ∈ edgeBoundary G X
          exact Or.inl (Or.inr h')
          exact Or.inr ⟨he, not_or.mpr ⟨h, h'⟩⟩
        · rintro ((he | he) | ⟨he, _⟩)
          · exact (mem_filter.mp he).1
          · exact (mem_filter.mp he).1
          · exact he
      nth_rw 1 [h_part]
      rw [Finset.sum_union, Finset.sum_union]
      · congr 1
        · congr 1
          · apply Finset.sum_congr rfl
            intro e he
            rw [ite_eq_left he]
          · apply Finset.sum_congr rfl
            intro e he
            have h_not_int : e ∉ internalEdges G X := fun h =>
              (Finset.disjoint_left.mp h_disj) h he
            rw [ite_eq_right h_not_int, ite_eq_left he]
        · apply Finset.sum_congr rfl
          intro e he
          simp only [mem_sdiff, mem_union, not_or] at he
          rw [ite_eq_right he.2.1, ite_eq_right he.2.2]
      · rw [Finset.disjoint_left]
        intro e he1 he2
        exact (Finset.disjoint_left.mp h_disj) he1 he2
      · rw [Finset.disjoint_left]
        intro e he1 he2
        have he2_not : e ∉ internalEdges G X ∪ edgeBoundary G X := (mem_sdiff.mp he2).2
        rw [mem_union, not_or] at he2_not
        rw [mem_union] at he1
        rcases he1 with he1 | he1
        · exact he2_not.1 he1
        · exact he2_not.2 he1
    rw [h_sum1, Finset.sum_const, Finset.sum_const, Finset.sum_const_zero, add_zero,
      smul_eq_mul, smul_eq_mul, mul_one]
    ring
  rw [h_eq, h_split]

/-- **A 2-regular component crosses every shore evenly.**

If every vertex of a finite simple graph has even degree, then each finite shore
has an even number of boundary edges. The degree-two/2-factor instance is the
special case `G.degree v = 2`; the proof uses only evenness of the degrees, not
any cycle enumeration. -/
theorem even_boundary_of_degree_two
    (H : SimpleGraph V) [DecidableRel H.Adj]
    (hdeg : ∀ v, Even (H.degree v)) (U : Finset V) :
    Even (edgeBoundary H U).card := by
  have hsum := sum_degree_eq_two_mul_internal_add_boundary H U
  have h_even_sum : Even (∑ v ∈ U, H.degree v) :=
    Finset.even_sum _ (fun v _ => hdeg v)
  rw [hsum] at h_even_sum
  rcases h_even_sum with ⟨k, hk⟩
  refine ⟨k - (internalEdges H U).card, ?_⟩
  omega

end SimpleGraph
