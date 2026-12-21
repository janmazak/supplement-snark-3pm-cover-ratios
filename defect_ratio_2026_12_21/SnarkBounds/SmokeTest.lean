module

public import Mathlib.Data.Rat.Lemmas
public import Mathlib.Algebra.Order.Field.Rat
public import Mathlib.Data.Finset.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Tauto
public import SnarkBounds.Basic
public import SnarkBounds.Boundary
public import SnarkBounds.FractionalMatching
public import SnarkBounds.EdmondsAxiom
public import SnarkBounds.KKNPair
public import Cubic.Matching.External.Edmonds

@[expose] public section


open Finset SimpleGraph

namespace SnarkBounds

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Target A: Smoke test -- uniform 1/3 fractional matching extension. -/
theorem fractional_matching_extension_smoke_test (G : SimpleGraph V) [DecidableRel G.Adj]
    (hC : IsCubic G) (hOdd : OddBoundaryGeThree G) (M1 M2 : Cubic.Matching.PerfectMatchingEdges G) :
    ∃ M3 : Cubic.Matching.PerfectMatchingEdges G,
      (covered3Card G M1 M2 M3 : ℚ) ≥
        (matchingUnionCard G M1 M2 : ℚ) + (1 / 3) * ((G.edgeFinset.card - matchingUnionCard G M1 M2 : ℕ) : ℚ) := by
  classical
  have hw := uniformWeight_is_fractional G hC hOdd
  let c : Sym2 V → ℚ := fun e => if e ∈ G.edgeFinset \ (M1.val ∪ M2.val) then 1 else 0
  obtain ⟨M3, h_obj, _⟩ := edmonds_weighted_rounding G (uniformWeight G) hw c
  refine ⟨M3, ?_⟩
  have h_obj_M3 : objective c G M3 = ((M3.val \ (M1.val ∪ M2.val)).card : ℚ) := by
    dsimp [objective, c]
    have h_eq : (∑ e ∈ M3.val, if e ∈ G.edgeFinset \ (M1.val ∪ M2.val) then (1 : ℚ) else 0) =
        ∑ e ∈ M3.val \ (M1.val ∪ M2.val), (1 : ℚ) := by
      rw [← Finset.sum_filter]
      apply Finset.sum_congr
      · ext e
        simp only [mem_filter, mem_sdiff]
        constructor
        · rintro ⟨heM3, heG, heU⟩; exact ⟨heM3, heU⟩
        · rintro ⟨heM3, heU⟩; exact ⟨heM3, M3.property.1 heM3, heU⟩
      · intros; rfl
    rw [h_eq, Finset.sum_const, nsmul_eq_mul, mul_one]
  have h_avg : (∑ e ∈ G.edgeFinset, c e * uniformWeight G e) =
      ((G.edgeFinset.card - matchingUnionCard G M1 M2 : ℕ) : ℚ) * (1 / 3) := by
    dsimp [c, uniformWeight, matchingUnionCard]
    have h_term : ∀ e ∈ G.edgeFinset,
        (if e ∈ G.edgeFinset \ (M1.val ∪ M2.val) then (1 : ℚ) else 0) *
        (if e ∈ G.edgeFinset then 1 / 3 else 0) =
        (if e ∈ G.edgeFinset \ (M1.val ∪ M2.val) then (1 / 3 : ℚ) else 0) := by
      intro e he
      by_cases heU : e ∈ M1.val ∪ M2.val
      · have h_not : e ∉ G.edgeFinset \ (M1.val ∪ M2.val) := fun h => (mem_sdiff.mp h).2 heU
        simp only [ite_eq_right h_not, zero_mul]
      · have h_in : e ∈ G.edgeFinset \ (M1.val ∪ M2.val) := mem_sdiff.mpr ⟨he, heU⟩
        simp only [ite_eq_left h_in, ite_eq_left he, one_mul]
    have h_sum_rew : (∑ e ∈ G.edgeFinset,
        (if e ∈ G.edgeFinset \ (M1.val ∪ M2.val) then (1 : ℚ) else 0) *
        (if e ∈ G.edgeFinset then 1 / 3 else 0)) =
        ∑ e ∈ G.edgeFinset, (if e ∈ G.edgeFinset \ (M1.val ∪ M2.val) then (1 / 3 : ℚ) else 0) :=
      Finset.sum_congr rfl h_term
    rw [h_sum_rew, ← Finset.sum_filter, Finset.filter_mem_eq_inter,
      inter_eq_right.mpr sdiff_subset, Finset.sum_const, nsmul_eq_mul]
    have h_sub : M1.val ∪ M2.val ⊆ G.edgeFinset := by
      intro e he
      simp only [mem_union] at he
      rcases he with he1 | he2
      · exact M1.property.1 he1
      · exact M2.property.1 he2
    have h_diff : (G.edgeFinset \ (M1.val ∪ M2.val)).card =
        G.edgeFinset.card - (M1.val ∪ M2.val).card := by
      have h2 := Finset.card_sdiff_add_card_eq_card h_sub
      omega
    rw [h_diff]
  rw [h_obj_M3, h_avg] at h_obj
  have h_cov : covered3Card G M1 M2 M3 = matchingUnionCard G M1 M2 + (M3.val \ (M1.val ∪ M2.val)).card := by
    dsimp [covered3Card, matchingUnionCard]
    have h_split : M1.val ∪ M2.val ∪ M3.val = (M1.val ∪ M2.val) ∪ (M3.val \ (M1.val ∪ M2.val)) := by
      ext e; simp only [mem_union, mem_sdiff]; tauto
    have h_disj : Disjoint (M1.val ∪ M2.val) (M3.val \ (M1.val ∪ M2.val)) := disjoint_sdiff_self_right
    rw [h_split, card_union_of_disjoint h_disj]
  have h_cov_cast : (covered3Card G M1 M2 M3 : ℚ) =
      (matchingUnionCard G M1 M2 : ℚ) + ((M3.val \ (M1.val ∪ M2.val)).card : ℚ) := by
    push_cast [h_cov]
    rfl
  rw [h_cov_cast]
  linarith [h_obj]

end SnarkBounds
