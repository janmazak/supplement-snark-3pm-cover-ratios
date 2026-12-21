module

public import Mathlib.Data.Rat.Lemmas
public import Mathlib.Algebra.Order.Field.Rat
public import Mathlib.Data.Finset.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Tauto
public import SnarkBounds.Basic
public import SnarkBounds.Boundary
public import SnarkBounds.FractionalMatching
public import SnarkBounds.EdmondsAxiom
public import Cubic.Matching.External.Edmonds
public import Cubic.Basic

@[expose] public section


open Finset SimpleGraph

namespace SnarkBounds

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Uniform fractional perfect matching w1(e) = 1/3. -/
def uniformWeight (G : SimpleGraph V) [DecidableRel G.Adj] (e : Sym2 V) : ℚ :=
  if e ∈ G.edgeFinset then 1 / 3 else 0

lemma uniformWeight_is_fractional (G : SimpleGraph V) [DecidableRel G.Adj]
    (hC : IsCubic G) (hOdd : OddBoundaryGeThree G) :
    Cubic.Matching.IsFractionalPerfectMatching G (uniformWeight G) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro e he
    simp only [uniformWeight, ite_eq_left he]
    constructor <;> linarith
  · intro e he
    simp only [uniformWeight, ite_eq_right he]
  · intro v
    dsimp [SimpleGraph.incident, uniformWeight]
    have h_eq : (∑ e ∈ G.edgeFinset.filter (fun e => v ∈ e),
        if e ∈ G.edgeFinset then (1 / 3 : ℚ) else 0) =
        ∑ e ∈ G.edgeFinset.filter (fun e => v ∈ e), (1 / 3 : ℚ) := by
      apply Finset.sum_congr rfl
      intro e he
      simp only [mem_filter] at he
      simp only [ite_eq_left he.1]
    rw [h_eq, Finset.sum_const, nsmul_eq_mul]
    have h_card : (G.edgeFinset.filter (fun e => v ∈ e)).card = 3 := by
      have := hC v
      dsimp [SimpleGraph.incident] at this
      exact this
    rw [h_card]
    norm_num
  · intro X hX
    dsimp [SimpleGraph.edgeBoundary, uniformWeight]
    have h_eq : (∑ e ∈ G.edgeFinset.filter (fun e => ∃ u ∈ X, ∃ w ∉ X, e = s(u, w)),
        if e ∈ G.edgeFinset then (1 / 3 : ℚ) else 0) =
        ∑ e ∈ G.edgeFinset.filter (fun e => ∃ u ∈ X, ∃ w ∉ X, e = s(u, w)), (1 / 3 : ℚ) := by
      apply Finset.sum_congr rfl
      intro e he
      simp only [mem_filter] at he
      simp only [ite_eq_left he.1]
    rw [h_eq, Finset.sum_const, nsmul_eq_mul]
    have h_bnd := hOdd X hX
    have h_cast : (3 : ℚ) ≤ ((SimpleGraph.edgeBoundary G X).card : ℚ) := by
      exact_mod_cast h_bnd
    change 1 ≤ ((SimpleGraph.edgeBoundary G X).card : ℚ) * (1 / 3)
    linarith

/-- Step B1: First matching M1 meeting every 3-edge odd boundary once. -/
lemma kkn_first_matching (G : SimpleGraph V) [DecidableRel G.Adj]
    (hC : IsCubic G) (hOdd : OddBoundaryGeThree G) :
    ∃ M1 : Cubic.Matching.PerfectMatchingEdges G,
      (∀ X : Finset V, Odd X.card → (SimpleGraph.edgeBoundary G X).card = 3 → crossingCard G M1.val X = 1) := by
  have hw := uniformWeight_is_fractional G hC hOdd
  obtain ⟨M1, _, h_tight⟩ := edmonds_weighted_rounding G (uniformWeight G) hw (fun _ => 0)
  refine ⟨M1, ?_⟩
  intro X hX h3
  have h_w : (∑ e ∈ (SimpleGraph.edgeBoundary G X), (uniformWeight G) e) = 1 := by
    dsimp [SimpleGraph.edgeBoundary, uniformWeight]
    have h_eq : (∑ e ∈ G.edgeFinset.filter (fun e => ∃ u ∈ X, ∃ w ∉ X, e = s(u, w)),
        if e ∈ G.edgeFinset then (1 / 3 : ℚ) else 0) =
        ∑ e ∈ G.edgeFinset.filter (fun e => ∃ u ∈ X, ∃ w ∉ X, e = s(u, w)), (1 / 3 : ℚ) := by
      apply Finset.sum_congr rfl
      intro e he
      simp only [mem_filter] at he
      simp only [ite_eq_left he.1]
    rw [h_eq, Finset.sum_const, nsmul_eq_mul]
    have h3_def : (G.edgeFinset.filter (fun e => ∃ u ∈ X, ∃ w ∉ X, e = s(u, w))).card = 3 := by
      have := h3
      exact this
    rw [h3_def]
    norm_num
  exact h_tight X hX h_w

/-- Second KKN weight vector w2 based on M1. -/
def kknSecondWeight (G : SimpleGraph V) [DecidableRel G.Adj] (M1 : Cubic.Matching.PerfectMatchingEdges G) (e : Sym2 V) : ℚ :=
  if e ∈ M1.val then 1 / 5
  else if e ∈ G.edgeFinset then 2 / 5
  else 0

lemma kknSecondWeight_is_fractional (G : SimpleGraph V) [DecidableRel G.Adj]
    (hC : IsCubic G) (hOdd : OddBoundaryGeThree G) (M1 : Cubic.Matching.PerfectMatchingEdges G)
    (hM1_3 : ∀ X : Finset V, Odd X.card → (SimpleGraph.edgeBoundary G X).card = 3 → crossingCard G M1.val X = 1) :
    Cubic.Matching.IsFractionalPerfectMatching G (kknSecondWeight G M1) := by
  classical
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro e he
    dsimp [kknSecondWeight]
    by_cases heM : e ∈ M1.val
    · simp only [ite_eq_left heM]; constructor <;> linarith
    · simp only [ite_eq_right heM, ite_eq_left he]; constructor <;> linarith
  · intro e he
    dsimp [kknSecondWeight]
    have heM : e ∉ M1.val := fun h => he (M1.property.1 h)
    simp only [ite_eq_right heM, ite_eq_right he]
  · intro v
    dsimp [SimpleGraph.incident, kknSecondWeight]
    have h_inc_split : (G.edgeFinset.filter (fun e => v ∈ e)) =
        (M1.val.filter (fun e => v ∈ e)) ∪ ((G.edgeFinset \ M1.val).filter (fun e => v ∈ e)) := by
      ext e
      simp only [mem_filter, mem_union, mem_sdiff]
      constructor
      · rintro ⟨heG, hv⟩
        by_cases heM : e ∈ M1.val
        · exact Or.inl ⟨heM, hv⟩
        · exact Or.inr ⟨⟨heG, heM⟩, hv⟩
      · rintro (⟨heM, hv⟩ | ⟨⟨heG, _⟩, hv⟩)
        · exact ⟨M1.property.1 heM, hv⟩
        · exact ⟨heG, hv⟩
    have h_disj : Disjoint (M1.val.filter (fun e => v ∈ e)) (((G.edgeFinset \ M1.val).filter (fun e => v ∈ e))) := by
      rw [Finset.disjoint_left]
      intro e he1 he2
      simp only [mem_filter, mem_sdiff] at he1 he2
      exact he2.1.2 he1.1
    rw [h_inc_split, Finset.sum_union h_disj]
    have h1 : (∑ e ∈ M1.val.filter (fun e => v ∈ e),
        (if e ∈ M1.val then (1 / 5 : ℚ) else if e ∈ G.edgeFinset then 2 / 5 else 0)) = 1 / 5 := by
      have h_eq : (∑ e ∈ M1.val.filter (fun e => v ∈ e),
          (if e ∈ M1.val then (1 / 5 : ℚ) else if e ∈ G.edgeFinset then 2 / 5 else 0)) =
          ∑ e ∈ M1.val.filter (fun e => v ∈ e), (1 / 5 : ℚ) := by
        apply Finset.sum_congr rfl
        intro e he
        simp only [mem_filter] at he
        simp only [ite_eq_left he.1]
      rw [h_eq, Finset.sum_const, nsmul_eq_mul]
      have h_card := M1.property.2 v
      rw [h_card]
      norm_num
    have h2 : (∑ e ∈ (G.edgeFinset \ M1.val).filter (fun e => v ∈ e),
        (if e ∈ M1.val then (1 / 5 : ℚ) else if e ∈ G.edgeFinset then 2 / 5 else 0)) = 4 / 5 := by
      have h_eq : (∑ e ∈ (G.edgeFinset \ M1.val).filter (fun e => v ∈ e),
          (if e ∈ M1.val then (1 / 5 : ℚ) else if e ∈ G.edgeFinset then 2 / 5 else 0)) =
          ∑ e ∈ (G.edgeFinset \ M1.val).filter (fun e => v ∈ e), (2 / 5 : ℚ) := by
        apply Finset.sum_congr rfl
        intro e he
        simp only [mem_filter, mem_sdiff] at he
        simp only [ite_eq_right he.1.2, ite_eq_left he.1.1]
      rw [h_eq, Finset.sum_const, nsmul_eq_mul]
      have h_card_tot := hC v
      dsimp [SimpleGraph.incident] at h_card_tot
      have h_card_M1 := M1.property.2 v
      have h_card_diff : ((G.edgeFinset \ M1.val).filter (fun e => v ∈ e)).card = 2 := by
        have h_sum_card := Finset.card_union_of_disjoint h_disj
        rw [← h_inc_split, h_card_tot, h_card_M1] at h_sum_card
        omega
      rw [h_card_diff]
      norm_num
    rw [h1, h2]
    norm_num
  · intro X hX
    dsimp [kknSecondWeight]
    have h_bnd_split : SimpleGraph.edgeBoundary G X =
        (M1.val ∩ SimpleGraph.edgeBoundary G X) ∪ ((G.edgeFinset \ M1.val) ∩ SimpleGraph.edgeBoundary G X) := by
      ext e
      simp only [mem_union, mem_inter, mem_sdiff, SimpleGraph.edgeBoundary, mem_filter]
      constructor
      · rintro ⟨heG, hu⟩
        by_cases heM : e ∈ M1.val
        · exact Or.inl ⟨heM, ⟨heG, hu⟩⟩
        · exact Or.inr ⟨⟨heG, heM⟩, ⟨heG, hu⟩⟩
      · rintro (⟨heM, ⟨heG, hu⟩⟩ | ⟨⟨heG, _⟩, ⟨_, hu⟩⟩)
        · exact ⟨heG, hu⟩
        · exact ⟨heG, hu⟩
    have h_disj : Disjoint (M1.val ∩ SimpleGraph.edgeBoundary G X) ((G.edgeFinset \ M1.val) ∩ SimpleGraph.edgeBoundary G X) := by
      rw [Finset.disjoint_left]
      intro e he1 he2
      simp only [mem_inter, mem_sdiff] at he1 he2
      exact he2.1.2 he1.1
    rw [h_bnd_split, Finset.sum_union h_disj]
    have h1 : (∑ e ∈ M1.val ∩ SimpleGraph.edgeBoundary G X,
        (if e ∈ M1.val then (1 / 5 : ℚ) else if e ∈ G.edgeFinset then 2 / 5 else 0)) =
        (crossingCard G M1.val X : ℚ) * (1 / 5) := by
      have h_eq : (∑ e ∈ M1.val ∩ SimpleGraph.edgeBoundary G X,
          (if e ∈ M1.val then (1 / 5 : ℚ) else if e ∈ G.edgeFinset then 2 / 5 else 0)) =
          ∑ e ∈ M1.val ∩ SimpleGraph.edgeBoundary G X, (1 / 5 : ℚ) := by
        apply Finset.sum_congr rfl
        intro e he
        simp only [mem_inter] at he
        simp only [ite_eq_left he.1]
      rw [h_eq, Finset.sum_const, nsmul_eq_mul]
      rfl
    have h2 : (∑ e ∈ (G.edgeFinset \ M1.val) ∩ SimpleGraph.edgeBoundary G X,
        (if e ∈ M1.val then (1 / 5 : ℚ) else if e ∈ G.edgeFinset then 2 / 5 else 0)) =
        (((SimpleGraph.edgeBoundary G X).card - crossingCard G M1.val X : ℕ) : ℚ) * (2 / 5) := by
      have h_eq : (∑ e ∈ (G.edgeFinset \ M1.val) ∩ SimpleGraph.edgeBoundary G X,
          (if e ∈ M1.val then (1 / 5 : ℚ) else if e ∈ G.edgeFinset then 2 / 5 else 0)) =
          ∑ e ∈ (G.edgeFinset \ M1.val) ∩ SimpleGraph.edgeBoundary G X, (2 / 5 : ℚ) := by
        apply Finset.sum_congr rfl
        intro e he
        simp only [mem_inter, mem_sdiff] at he
        simp only [ite_eq_right he.1.2, ite_eq_left he.1.1]
      rw [h_eq, Finset.sum_const, nsmul_eq_mul]
      have h_card_diff : ((G.edgeFinset \ M1.val) ∩ SimpleGraph.edgeBoundary G X).card =
          (SimpleGraph.edgeBoundary G X).card - crossingCard G M1.val X := by
        have h_sum_card : (SimpleGraph.edgeBoundary G X).card = (M1.val ∩ SimpleGraph.edgeBoundary G X).card +
            ((G.edgeFinset \ M1.val) ∩ SimpleGraph.edgeBoundary G X).card := by
          rw [← Finset.card_union_of_disjoint h_disj, ← h_bnd_split]
        dsimp [crossingCard]
        omega
      rw [h_card_diff]
    rw [h1, h2]
    have h_odd_ge := hOdd X hX
    have h_cross_le : crossingCard G M1.val X ≤ (SimpleGraph.edgeBoundary G X).card := by
      dsimp [crossingCard]
      exact card_le_card inter_subset_right
    by_cases hk3 : (SimpleGraph.edgeBoundary G X).card = 3
    · have h_cross1 := hM1_3 X hX hk3
      rw [hk3, h_cross1]
      norm_num
    · have h_cross_odd := odd_crossingCard_of_odd G M1 X hX
      rcases h_cross_odd with ⟨a0, ha0⟩
      have h_nat_ge : crossingCard G M1.val X + 2 * ((SimpleGraph.edgeBoundary G X).card - crossingCard G M1.val X) ≥ 5 := by
        omega
      have h_cast_ge : ((crossingCard G M1.val X + 2 * ((SimpleGraph.edgeBoundary G X).card - crossingCard G M1.val X) : ℕ) : ℚ) ≥ 5 := by
        exact_mod_cast h_nat_ge
      have h_distrib : ((crossingCard G M1.val X + 2 * ((SimpleGraph.edgeBoundary G X).card - crossingCard G M1.val X) : ℕ) : ℚ) =
          (crossingCard G M1.val X : ℚ) + 2 * (((SimpleGraph.edgeBoundary G X).card - crossingCard G M1.val X : ℕ) : ℚ) := by
        push_cast
        rfl
      rw [h_distrib] at h_cast_ge
      linarith

/-- Target B: The Kaiser--Kral--Norine two-matching pair. -/
theorem kkn_pair (G : SimpleGraph V) [DecidableRel G.Adj]
    (hC : IsCubic G) (hOdd : OddBoundaryGeThree G) :
    ∃ M1 M2 : Cubic.Matching.PerfectMatchingEdges G,
      5 * matchingUnionCard G M1 M2 ≥ 3 * G.edgeFinset.card ∧
      (∀ X : Finset V, Odd X.card → (SimpleGraph.edgeBoundary G X).card = 3 → crossingCard G M1.val X = 1) ∧
      (∀ X : Finset V, Odd X.card → (SimpleGraph.edgeBoundary G X).card = 3 → crossingCard G M2.val X = 1) ∧
      (∀ X : Finset V, Odd X.card → (SimpleGraph.edgeBoundary G X).card = 5 → SimpleGraph.edgeBoundary G X ⊆ M1.val →
        crossingCard G M2.val X = 1) := by
  classical
  obtain ⟨M1, hM1_3⟩ := kkn_first_matching G hC hOdd
  have hw2 := kknSecondWeight_is_fractional G hC hOdd M1 hM1_3
  -- Objective: indicator of E(G) \ M1
  let c : Sym2 V → ℚ := fun e => if e ∈ G.edgeFinset \ M1.val then 1 else 0
  obtain ⟨M2, h_obj, h_tight⟩ := edmonds_weighted_rounding G (kknSecondWeight G M1) hw2 c
  refine ⟨M1, M2, ?_, hM1_3, ?_, ?_⟩
  · -- Prove 5 * unionCard >= 3 * edgeCount
    have h_obj_M2 : objective c G M2 = ((M2.val \ M1.val).card : ℚ) := by
      dsimp [objective, c]
      have h_eq : (∑ e ∈ M2.val, if e ∈ G.edgeFinset \ M1.val then (1 : ℚ) else 0) =
          ∑ e ∈ M2.val \ M1.val, (1 : ℚ) := by
        rw [← Finset.sum_filter]
        apply Finset.sum_congr
        · ext e
          simp only [mem_filter, mem_sdiff]
          constructor
          · rintro ⟨heM2, heG, heM1⟩; exact ⟨heM2, heM1⟩
          · rintro ⟨heM2, heM1⟩; exact ⟨heM2, M2.property.1 heM2, heM1⟩
        · intros; rfl
      rw [h_eq, Finset.sum_const, nsmul_eq_mul, mul_one]
    have h_avg : (∑ e ∈ G.edgeFinset, c e * kknSecondWeight G M1 e) =
        ((G.edgeFinset.card - M1.val.card : ℕ) : ℚ) * (2 / 5) := by
      dsimp [c, kknSecondWeight]
      have h_term : ∀ e ∈ G.edgeFinset,
          (if e ∈ G.edgeFinset \ M1.val then (1 : ℚ) else 0) *
          (if e ∈ M1.val then (1 / 5 : ℚ) else if e ∈ G.edgeFinset then 2 / 5 else 0) =
          (if e ∈ G.edgeFinset \ M1.val then (2 / 5 : ℚ) else 0) := by
        intro e he
        by_cases heM : e ∈ M1.val
        · have h_not : e ∉ G.edgeFinset \ M1.val := fun h => (mem_sdiff.mp h).2 heM
          simp only [ite_eq_right h_not, zero_mul]
        · have h_in : e ∈ G.edgeFinset \ M1.val := mem_sdiff.mpr ⟨he, heM⟩
          simp only [ite_eq_left h_in, ite_eq_right heM, ite_eq_left he, one_mul]
      have h_sum_rew : (∑ e ∈ G.edgeFinset,
          (if e ∈ G.edgeFinset \ M1.val then (1 : ℚ) else 0) *
          (if e ∈ M1.val then (1 / 5 : ℚ) else if e ∈ G.edgeFinset then 2 / 5 else 0)) =
          ∑ e ∈ G.edgeFinset, (if e ∈ G.edgeFinset \ M1.val then (2 / 5 : ℚ) else 0) :=
        Finset.sum_congr rfl h_term
      rw [h_sum_rew, ← Finset.sum_filter, Finset.filter_mem_eq_inter,
        inter_eq_right.mpr sdiff_subset, Finset.sum_const, nsmul_eq_mul]
      have h_diff : (G.edgeFinset \ M1.val).card =
          G.edgeFinset.card - M1.val.card := by
        have h2 := Finset.card_sdiff_add_card_eq_card M1.property.1
        omega
      rw [h_diff]
    rw [h_obj_M2, h_avg] at h_obj
    have h_union : matchingUnionCard G M1 M2 = M1.val.card + (M2.val \ M1.val).card := by
      dsimp [matchingUnionCard]
      have h_split : M1.val ∪ M2.val = M1.val ∪ (M2.val \ M1.val) := by
        ext e; simp only [mem_union, mem_sdiff]; tauto
      have h_disj : Disjoint M1.val (M2.val \ M1.val) := disjoint_sdiff_self_right
      rw [h_split, card_union_of_disjoint h_disj]
    have h_M1_card := matching_card_eq G M1
    have h_cubic := cubic_edge_count G hC
    have h_M1_rel : 3 * M1.val.card = G.edgeFinset.card := by
      omega
    have h_sub_nat : G.edgeFinset.card - M1.val.card = 2 * M1.val.card := by
      omega
    rw [h_sub_nat] at h_obj
    have h_q : 5 * ((M2.val \ M1.val).card : ℚ) ≥ 4 * (M1.val.card : ℚ) := by
      push_cast at h_obj ⊢
      linarith [h_obj]
    have h_cast_nat : 5 * (M2.val \ M1.val).card ≥ 4 * M1.val.card := by
      exact_mod_cast h_q
    omega
  · -- M2 crosses every 3-edge odd boundary once
    intro X hX h3
    have h_w : (∑ e ∈ (SimpleGraph.edgeBoundary G X), (kknSecondWeight G M1) e) = 1 := by
      dsimp [kknSecondWeight]
      have h_cross1 := hM1_3 X hX h3
      have h_bnd_split : SimpleGraph.edgeBoundary G X =
          (M1.val ∩ SimpleGraph.edgeBoundary G X) ∪ ((G.edgeFinset \ M1.val) ∩ SimpleGraph.edgeBoundary G X) := by
        ext e
        simp only [mem_union, mem_inter, mem_sdiff, SimpleGraph.edgeBoundary, mem_filter]
        constructor
        · rintro ⟨heG, hu⟩
          by_cases heM : e ∈ M1.val
          · exact Or.inl ⟨heM, ⟨heG, hu⟩⟩
          · exact Or.inr ⟨⟨heG, heM⟩, ⟨heG, hu⟩⟩
        · rintro (⟨heM, ⟨heG, hu⟩⟩ | ⟨⟨heG, _⟩, ⟨_, hu⟩⟩)
          · exact ⟨heG, hu⟩
          · exact ⟨heG, hu⟩
      have h_disj : Disjoint (M1.val ∩ SimpleGraph.edgeBoundary G X) ((G.edgeFinset \ M1.val) ∩ SimpleGraph.edgeBoundary G X) := by
        rw [Finset.disjoint_left]
        intro e he1 he2
        simp only [mem_inter, mem_sdiff] at he1 he2
        exact he2.1.2 he1.1
      rw [h_bnd_split, Finset.sum_union h_disj]
      have h1 : (∑ e ∈ M1.val ∩ SimpleGraph.edgeBoundary G X,
          (if e ∈ M1.val then (1 / 5 : ℚ) else if e ∈ G.edgeFinset then 2 / 5 else 0)) = 1 / 5 := by
        have h_eq : (∑ e ∈ M1.val ∩ SimpleGraph.edgeBoundary G X,
            (if e ∈ M1.val then (1 / 5 : ℚ) else if e ∈ G.edgeFinset then 2 / 5 else 0)) =
            ∑ e ∈ M1.val ∩ SimpleGraph.edgeBoundary G X, (1 / 5 : ℚ) := by
          apply Finset.sum_congr rfl
          intro e he
          simp only [mem_inter] at he
          simp only [ite_eq_left he.1]
        rw [h_eq, Finset.sum_const, nsmul_eq_mul]
        dsimp [crossingCard] at h_cross1
        rw [h_cross1]
        norm_num
      have h2 : (∑ e ∈ (G.edgeFinset \ M1.val) ∩ SimpleGraph.edgeBoundary G X,
          (if e ∈ M1.val then (1 / 5 : ℚ) else if e ∈ G.edgeFinset then 2 / 5 else 0)) = 4 / 5 := by
        have h_eq : (∑ e ∈ (G.edgeFinset \ M1.val) ∩ SimpleGraph.edgeBoundary G X,
            (if e ∈ M1.val then (1 / 5 : ℚ) else if e ∈ G.edgeFinset then 2 / 5 else 0)) =
            ∑ e ∈ (G.edgeFinset \ M1.val) ∩ SimpleGraph.edgeBoundary G X, (2 / 5 : ℚ) := by
          apply Finset.sum_congr rfl
          intro e he
          simp only [mem_inter, mem_sdiff] at he
          simp only [ite_eq_right he.1.2, ite_eq_left he.1.1]
        rw [h_eq, Finset.sum_const, nsmul_eq_mul]
        have h_card_diff : ((G.edgeFinset \ M1.val) ∩ SimpleGraph.edgeBoundary G X).card = 2 := by
          have h_sum_card : (SimpleGraph.edgeBoundary G X).card = (M1.val ∩ SimpleGraph.edgeBoundary G X).card +
              ((G.edgeFinset \ M1.val) ∩ SimpleGraph.edgeBoundary G X).card := by
            rw [← Finset.card_union_of_disjoint h_disj, ← h_bnd_split]
          dsimp [crossingCard] at h_cross1
          rw [h3, h_cross1] at h_sum_card
          omega
        rw [h_card_diff]
        norm_num
      rw [h1, h2]
      norm_num
    exact h_tight X hX h_w
  · -- M2 crosses every M1-full 5-boundary once
    intro X hX h5 h_sub
    have h_w : (∑ e ∈ (SimpleGraph.edgeBoundary G X), (kknSecondWeight G M1) e) = 1 := by
      dsimp [kknSecondWeight]
      have h_eq : (∑ e ∈ SimpleGraph.edgeBoundary G X,
          (if e ∈ M1.val then (1 / 5 : ℚ) else if e ∈ G.edgeFinset then 2 / 5 else 0)) =
          ∑ e ∈ SimpleGraph.edgeBoundary G X, (1 / 5 : ℚ) := by
        apply Finset.sum_congr rfl
        intro e he
        simp only [ite_eq_left (h_sub he)]
      rw [h_eq, Finset.sum_const, nsmul_eq_mul, h5]
      norm_num
    exact h_tight X hX h_w

end SnarkBounds
