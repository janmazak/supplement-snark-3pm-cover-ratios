module

public import Mathlib.Data.Rat.Lemmas
public import Mathlib.Algebra.Order.Field.Rat
public import Mathlib.Data.Finset.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Tauto
public import SnarkBounds.Basic
public import SnarkBounds.Boundary
public import SnarkBounds.FractionalMatching
public import SnarkBounds.EdmondsAxiom
public import SnarkBounds.Arithmetic
public import SnarkBounds.KKNPair
public import Cubic.Matching.External.Edmonds
public import Cubic.Basic

@[expose] public section


open Finset SimpleGraph

namespace SnarkBounds

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Modular interface: every perfect matching crosses any 5-edge odd boundary at most 3 times. -/
def FiveBoundaryMatchingBound (G : SimpleGraph V) [DecidableRel G.Adj] : Prop :=
  ∀ M : Cubic.Matching.PerfectMatchingEdges G, ∀ X : Finset V, Odd X.card → (SimpleGraph.edgeBoundary G X).card = 5 →
    crossingCard G M.val X ≤ 3

/-- First-stage weight vector y2 for the 149/189 theorem. -/
def noCyclicFiveWeight2 (G : SimpleGraph V) [DecidableRel G.Adj] (M1 : Cubic.Matching.PerfectMatchingEdges G) (e : Sym2 V) : ℚ :=
  if e ∈ M1.val then 1 / 7
  else if e ∈ G.edgeFinset then 3 / 7
  else 0

lemma noCyclicFiveWeight2_is_fractional (G : SimpleGraph V) [DecidableRel G.Adj]
    (hC : IsCubic G) (hOdd : OddBoundaryGeThree G) (hFive : FiveBoundaryMatchingBound G)
    (M1 : Cubic.Matching.PerfectMatchingEdges G)
    (hM1_3 : ∀ X : Finset V, Odd X.card → (SimpleGraph.edgeBoundary G X).card = 3 → crossingCard G M1.val X = 1) :
    Cubic.Matching.IsFractionalPerfectMatching G (noCyclicFiveWeight2 G M1) := by
  classical
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro e he
    dsimp [noCyclicFiveWeight2]
    by_cases heM : e ∈ M1.val
    · simp only [ite_eq_left heM]; constructor <;> linarith
    · simp only [ite_eq_right heM, ite_eq_left he]; constructor <;> linarith
  · intro e he
    dsimp [noCyclicFiveWeight2]
    have heM : e ∉ M1.val := fun h => he (M1.property.1 h)
    simp only [ite_eq_right heM, ite_eq_right he]
  · intro v
    dsimp [SimpleGraph.incident]
    obtain ⟨e1, he1⟩ : ∃ e1, (M1.val.filter (fun e => v ∈ e)) = {e1} := by
      have := M1.property.2 v; rw [card_eq_one] at this; exact this
    have he1_in : e1 ∈ M1.val ∧ v ∈ e1 := by
      have : e1 ∈ {e1} := mem_singleton_self e1; rw [← he1] at this; exact mem_filter.mp this
    have h_inc_split : (G.edgeFinset.filter (fun e => v ∈ e)) =
        {e1} ∪ ((G.edgeFinset.filter (fun e => v ∈ e)) \ {e1}) := by
      ext e; simp only [mem_filter, mem_union, mem_singleton, mem_sdiff]
      constructor
      · intro he; by_cases h : e = e1; exact Or.inl h; exact Or.inr ⟨he, h⟩
      · rintro (rfl | ⟨he, _⟩); exact ⟨M1.property.1 he1_in.1, he1_in.2⟩; exact he
    have hd : Disjoint ({e1} : Finset (Sym2 V)) ((G.edgeFinset.filter (fun e => v ∈ e)) \ {e1}) := disjoint_sdiff_self_right
    rw [h_inc_split, Finset.sum_union hd]
    have h1 : (∑ e ∈ ({e1} : Finset (Sym2 V)), noCyclicFiveWeight2 G M1 e) = 1 / 7 := by
      dsimp [noCyclicFiveWeight2]
      simp only [Finset.sum_singleton, ite_eq_left he1_in.1]
    have h2 : (∑ e ∈ (G.edgeFinset.filter (fun e => v ∈ e)) \ {e1}, noCyclicFiveWeight2 G M1 e) = 6 / 7 := by
      have h_each : ∀ e ∈ (G.edgeFinset.filter (fun e => v ∈ e)) \ {e1}, noCyclicFiveWeight2 G M1 e = 3 / 7 := by
        intro e he
        simp only [mem_sdiff, mem_filter, mem_singleton] at he
        have he_not1 : e ∉ M1.val := by
          intro h; have : e ∈ M1.val.filter (fun e => v ∈ e) := mem_filter.mpr ⟨h, he.1.2⟩
          rw [he1, mem_singleton] at this; exact he.2 this
        dsimp [noCyclicFiveWeight2]
        simp only [ite_eq_right he_not1, ite_eq_left he.1.1]
      rw [Finset.sum_congr rfl h_each, Finset.sum_const, nsmul_eq_mul]
      have h_diff_card : ((G.edgeFinset.filter (fun e => v ∈ e)) \ {e1}).card = 2 := by
        have h_sub : ({e1} : Finset (Sym2 V)) ⊆ G.edgeFinset.filter (fun e => v ∈ e) := by
          simp only [singleton_subset_iff, mem_filter]; exact ⟨M1.property.1 he1_in.1, he1_in.2⟩
        have h_card := hC v
        dsimp [SimpleGraph.incident] at h_card
        have h2 := Finset.card_sdiff_add_card_eq_card h_sub
        have hs1 : ({e1} : Finset (Sym2 V)).card = 1 := Finset.card_singleton _
        omega
      rw [h_diff_card]
      norm_num
    rw [h1, h2]
    norm_num
  · intro X hX
    dsimp [noCyclicFiveWeight2]
    have h_bnd_split : SimpleGraph.edgeBoundary G X =
        (M1.val ∩ SimpleGraph.edgeBoundary G X) ∪ ((G.edgeFinset \ M1.val) ∩ SimpleGraph.edgeBoundary G X) := by
      ext e; simp only [mem_union, mem_inter, mem_sdiff, SimpleGraph.edgeBoundary, mem_filter]
      constructor
      · intro he; by_cases h : e ∈ M1.val; exact Or.inl ⟨h, he⟩; exact Or.inr ⟨⟨he.1, h⟩, he⟩
      · rintro (⟨_, he⟩ | ⟨_, he⟩); exact he; exact he
    have h_disj : Disjoint (M1.val ∩ SimpleGraph.edgeBoundary G X) ((G.edgeFinset \ M1.val) ∩ SimpleGraph.edgeBoundary G X) := by
      rw [Finset.disjoint_left]; intro e he1 he2; simp only [mem_inter, mem_sdiff] at he1 he2; exact he2.1.2 he1.1
    rw [h_bnd_split, Finset.sum_union h_disj]
    have h1 : (∑ e ∈ M1.val ∩ SimpleGraph.edgeBoundary G X,
        (if e ∈ M1.val then (1 / 7 : ℚ) else if e ∈ G.edgeFinset then 3 / 7 else 0)) =
        (crossingCard G M1.val X : ℚ) * (1 / 7) := by
      have h_eq : (∑ e ∈ M1.val ∩ SimpleGraph.edgeBoundary G X,
          (if e ∈ M1.val then (1 / 7 : ℚ) else if e ∈ G.edgeFinset then 3 / 7 else 0)) =
          ∑ e ∈ M1.val ∩ SimpleGraph.edgeBoundary G X, (1 / 7 : ℚ) := by
          apply Finset.sum_congr rfl; intro e he; simp only [mem_inter] at he; simp only [ite_eq_left he.1]
      rw [h_eq, Finset.sum_const, nsmul_eq_mul]
      rfl
    have h2 : (∑ e ∈ (G.edgeFinset \ M1.val) ∩ SimpleGraph.edgeBoundary G X,
        (if e ∈ M1.val then (1 / 7 : ℚ) else if e ∈ G.edgeFinset then 3 / 7 else 0)) =
        (((SimpleGraph.edgeBoundary G X).card - crossingCard G M1.val X : ℕ) : ℚ) * (3 / 7) := by
      have h_eq : (∑ e ∈ (G.edgeFinset \ M1.val) ∩ SimpleGraph.edgeBoundary G X,
          (if e ∈ M1.val then (1 / 7 : ℚ) else if e ∈ G.edgeFinset then 3 / 7 else 0)) =
          ∑ e ∈ (G.edgeFinset \ M1.val) ∩ SimpleGraph.edgeBoundary G X, (3 / 7 : ℚ) := by
        apply Finset.sum_congr rfl; intro e he; simp only [mem_inter, mem_sdiff] at he; simp only [ite_eq_right he.1.2, ite_eq_left he.1.1]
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
    have hk_odd := odd_boundary_of_odd G hC X hX
    have ha_odd := odd_crossingCard_of_odd G M1 X hX
    have ha_le : crossingCard G M1.val X ≤ (SimpleGraph.edgeBoundary G X).card := card_le_card inter_subset_right
    have hk_ge3 : 3 ≤ (SimpleGraph.edgeBoundary G X).card := hOdd X hX
    by_cases hk3 : (SimpleGraph.edgeBoundary G X).card = 3
    · have ha1 := hM1_3 X hX hk3
      rw [hk3, ha1]
      norm_num
    · by_cases hk5 : (SimpleGraph.edgeBoundary G X).card = 5
      · have ha_le3 := hFive M1 X hX hk5
        have h_nat : (crossingCard G M1.val X) + 3 * ((SimpleGraph.edgeBoundary G X).card - crossingCard G M1.val X) ≥ 7 := by
          omega
        have h_cast : (crossingCard G M1.val X : ℚ) + 3 * (((SimpleGraph.edgeBoundary G X).card - crossingCard G M1.val X : ℕ) : ℚ) ≥ 7 := by
          exact_mod_cast h_nat
        linarith
      · by_cases hk7 : (SimpleGraph.edgeBoundary G X).card = 7
        · have h_nat : (crossingCard G M1.val X) + 3 * ((SimpleGraph.edgeBoundary G X).card - crossingCard G M1.val X) ≥ 7 := by
            omega
          have h_cast : (crossingCard G M1.val X : ℚ) + 3 * (((SimpleGraph.edgeBoundary G X).card - crossingCard G M1.val X : ℕ) : ℚ) ≥ 7 := by
            exact_mod_cast h_nat
          linarith
        · have hk_mod := Nat.odd_iff.mp hk_odd
          have h_nat : (crossingCard G M1.val X) + 3 * ((SimpleGraph.edgeBoundary G X).card - crossingCard G M1.val X) ≥ 7 := by
            omega
          have h_cast : (crossingCard G M1.val X : ℚ) + 3 * (((SimpleGraph.edgeBoundary G X).card - crossingCard G M1.val X : ℕ) : ℚ) ≥ 7 := by
            exact_mod_cast h_nat
          linarith

/-- The 13/21 two-matching pair under the no-cyclic-5 hypothesis. -/
lemma noCyclicFive_pair (G : SimpleGraph V) [DecidableRel G.Adj]
    (hC : IsCubic G) (hOdd : OddBoundaryGeThree G) (hFive : FiveBoundaryMatchingBound G) :
    ∃ M1 M2 : Cubic.Matching.PerfectMatchingEdges G,
      21 * matchingUnionCard G M1 M2 ≥ 13 * G.edgeFinset.card ∧
      (∀ X : Finset V, Odd X.card → (SimpleGraph.edgeBoundary G X).card = 3 → crossingCard G M1.val X = 1) ∧
      (∀ X : Finset V, Odd X.card → (SimpleGraph.edgeBoundary G X).card = 3 → crossingCard G M2.val X = 1) ∧
      (∀ X : Finset V, Odd X.card → (SimpleGraph.edgeBoundary G X).card = 7 → SimpleGraph.edgeBoundary G X ⊆ M1.val →
        crossingCard G M2.val X = 1) := by
  classical
  obtain ⟨M1, hM1_3⟩ := kkn_first_matching G hC hOdd
  have hw2 := noCyclicFiveWeight2_is_fractional G hC hOdd hFive M1 hM1_3
  let c : Sym2 V → ℚ := fun e => if e ∈ G.edgeFinset \ M1.val then 1 else 0
  obtain ⟨M2, h_obj, h_tight⟩ := edmonds_weighted_rounding G (noCyclicFiveWeight2 G M1) hw2 c
  refine ⟨M1, M2, ?_, hM1_3, ?_, ?_⟩
  · -- 21 * unionCard >= 13 * edgeCount
    have h_obj_M2 : objective c G M2 = ((M2.val \ M1.val).card : ℚ) := by
      dsimp [objective, c]
      have h_eq : (∑ e ∈ M2.val, if e ∈ G.edgeFinset \ M1.val then (1 : ℚ) else 0) =
          ∑ e ∈ M2.val \ M1.val, (1 : ℚ) := by
        rw [← Finset.sum_filter]
        apply Finset.sum_congr
        · ext e; simp only [mem_filter, mem_sdiff]; constructor; rintro ⟨heM2, _, heM1⟩; exact ⟨heM2, heM1⟩; rintro ⟨heM2, heM1⟩; exact ⟨heM2, M2.property.1 heM2, heM1⟩
        · intros; rfl
      rw [h_eq, Finset.sum_const, nsmul_eq_mul, mul_one]
    have h_avg : (∑ e ∈ G.edgeFinset, c e * noCyclicFiveWeight2 G M1 e) =
        ((G.edgeFinset.card - M1.val.card : ℕ) : ℚ) * (3 / 7) := by
      dsimp [c, noCyclicFiveWeight2]
      have h_term : ∀ e ∈ G.edgeFinset,
          (if e ∈ G.edgeFinset \ M1.val then (1 : ℚ) else 0) *
          (if e ∈ M1.val then (1 / 7 : ℚ) else if e ∈ G.edgeFinset then 3 / 7 else 0) =
          (if e ∈ G.edgeFinset \ M1.val then (3 / 7 : ℚ) else 0) := by
        intro e he
        by_cases heM : e ∈ M1.val
        · have h_not : e ∉ G.edgeFinset \ M1.val := fun h => (mem_sdiff.mp h).2 heM
          simp only [ite_eq_right h_not, zero_mul]
        · have h_in : e ∈ G.edgeFinset \ M1.val := mem_sdiff.mpr ⟨he, heM⟩
          simp only [ite_eq_left h_in, ite_eq_right heM, ite_eq_left he, one_mul]
      have h_sum_rew : (∑ e ∈ G.edgeFinset,
          (if e ∈ G.edgeFinset \ M1.val then (1 : ℚ) else 0) *
          (if e ∈ M1.val then (1 / 7 : ℚ) else if e ∈ G.edgeFinset then 3 / 7 else 0)) =
          ∑ e ∈ G.edgeFinset, (if e ∈ G.edgeFinset \ M1.val then (3 / 7 : ℚ) else 0) :=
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
    have h_M1_rel : 3 * M1.val.card = G.edgeFinset.card := by omega
    have h_sub_nat : G.edgeFinset.card - M1.val.card = 2 * M1.val.card := by omega
    rw [h_sub_nat] at h_obj
    have h_q : 7 * ((M2.val \ M1.val).card : ℚ) ≥ 6 * (M1.val.card : ℚ) := by
      push_cast at h_obj ⊢; linarith [h_obj]
    have h_cast_nat : 7 * (M2.val \ M1.val).card ≥ 6 * M1.val.card := by exact_mod_cast h_q
    omega
  · -- M2 crosses every 3-edge odd boundary once
    intro X hX h3
    have h_w : (∑ e ∈ (SimpleGraph.edgeBoundary G X), (noCyclicFiveWeight2 G M1) e) = 1 := by
      dsimp [noCyclicFiveWeight2]
      have h_cross1 := hM1_3 X hX h3
      have h_bnd_split : SimpleGraph.edgeBoundary G X =
          (M1.val ∩ SimpleGraph.edgeBoundary G X) ∪ ((G.edgeFinset \ M1.val) ∩ SimpleGraph.edgeBoundary G X) := by
        ext e; simp only [mem_union, mem_inter, mem_sdiff, SimpleGraph.edgeBoundary, mem_filter]
        constructor
        · intro he; by_cases h : e ∈ M1.val; exact Or.inl ⟨h, he⟩; exact Or.inr ⟨⟨he.1, h⟩, he⟩
        · rintro (⟨_, he⟩ | ⟨_, he⟩); exact he; exact he
      have h_disj : Disjoint (M1.val ∩ SimpleGraph.edgeBoundary G X) ((G.edgeFinset \ M1.val) ∩ SimpleGraph.edgeBoundary G X) := by
        rw [Finset.disjoint_left]; intro e he1 he2; simp only [mem_inter, mem_sdiff] at he1 he2; exact he2.1.2 he1.1
      rw [h_bnd_split, Finset.sum_union h_disj]
      have h1 : (∑ e ∈ M1.val ∩ SimpleGraph.edgeBoundary G X,
          (if e ∈ M1.val then (1 / 7 : ℚ) else if e ∈ G.edgeFinset then 3 / 7 else 0)) = 1 / 7 := by
        have h_eq : (∑ e ∈ M1.val ∩ SimpleGraph.edgeBoundary G X,
            (if e ∈ M1.val then (1 / 7 : ℚ) else if e ∈ G.edgeFinset then 3 / 7 else 0)) =
            ∑ e ∈ M1.val ∩ SimpleGraph.edgeBoundary G X, (1 / 7 : ℚ) := by
          apply Finset.sum_congr rfl; intro e he; simp only [mem_inter] at he; simp only [ite_eq_left he.1]
        rw [h_eq, Finset.sum_const, nsmul_eq_mul]
        dsimp [crossingCard] at h_cross1
        rw [h_cross1]
        norm_num
      have h2 : (∑ e ∈ (G.edgeFinset \ M1.val) ∩ SimpleGraph.edgeBoundary G X,
          (if e ∈ M1.val then (1 / 7 : ℚ) else if e ∈ G.edgeFinset then 3 / 7 else 0)) = 6 / 7 := by
        have h_eq : (∑ e ∈ (G.edgeFinset \ M1.val) ∩ SimpleGraph.edgeBoundary G X,
            (if e ∈ M1.val then (1 / 7 : ℚ) else if e ∈ G.edgeFinset then 3 / 7 else 0)) =
            ∑ e ∈ (G.edgeFinset \ M1.val) ∩ SimpleGraph.edgeBoundary G X, (3 / 7 : ℚ) := by
          apply Finset.sum_congr rfl; intro e he; simp only [mem_inter, mem_sdiff] at he; simp only [ite_eq_right he.1.2, ite_eq_left he.1.1]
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
  · -- M2 crosses every M1-full 7-boundary once
    intro X hX h7 h_sub
    have h_w : (∑ e ∈ (SimpleGraph.edgeBoundary G X), (noCyclicFiveWeight2 G M1) e) = 1 := by
      dsimp [noCyclicFiveWeight2]
      have h_eq : (∑ e ∈ SimpleGraph.edgeBoundary G X,
          (if e ∈ M1.val then (1 / 7 : ℚ) else if e ∈ G.edgeFinset then 3 / 7 else 0)) =
          ∑ e ∈ SimpleGraph.edgeBoundary G X, (1 / 7 : ℚ) := by
        apply Finset.sum_congr rfl; intro e he; simp only [ite_eq_left (h_sub he)]
      rw [h_eq, Finset.sum_const, nsmul_eq_mul, h7]
      norm_num
    exact h_tight X hX h_w

/-- Step E2 weight vector y3. -/
def noCyclicFiveWeight3 (G : SimpleGraph V) [DecidableRel G.Adj] (M1 M2 : Cubic.Matching.PerfectMatchingEdges G) (e : Sym2 V) : ℚ :=
  if e ∈ M1.val ∧ e ∈ M2.val then 1 / 9
  else if e ∈ M1.val ∨ e ∈ M2.val then 5 / 18
  else if e ∈ G.edgeFinset then 4 / 9
  else 0

lemma noCyclicFiveWeight3_boundary_eval (G : SimpleGraph V) [DecidableRel G.Adj]
    (M1 M2 : Cubic.Matching.PerfectMatchingEdges G) (X : Finset V) :
    (∑ e ∈ (SimpleGraph.edgeBoundary G X), (noCyclicFiveWeight3 G M1 M2) e) =
      (4 * ((SimpleGraph.edgeBoundary G X).card : ℚ) / 9) - ((crossingCard G M1.val X : ℚ) + (crossingCard G M2.val X : ℚ)) / 6 := by
  classical
  let S := SimpleGraph.edgeBoundary G X
  let S11 := S ∩ (M1.val ∩ M2.val)
  let S10 := (S ∩ M1.val) \ M2.val
  let S01 := (S ∩ M2.val) \ M1.val
  let S00 := S \ (M1.val ∪ M2.val)
  have h_part : S = S11 ∪ S10 ∪ S01 ∪ S00 := by
    ext e; simp only [mem_union, mem_inter, mem_sdiff, S, S11, S10, S01, S00]; tauto
  have hd1 : Disjoint S11 S10 := by
    rw [Finset.disjoint_left]; intro e h1 h2
    have h1_in : e ∈ M2.val := (mem_inter.mp (mem_inter.mp h1).2).2
    have h2_not : e ∉ M2.val := (mem_sdiff.mp h2).2
    exact h2_not h1_in
  have hd2 : Disjoint (S11 ∪ S10) S01 := by
    rw [Finset.disjoint_left]; intro e h1 h2; rw [mem_union] at h1
    have h2_not : e ∉ M1.val := (mem_sdiff.mp h2).2
    rcases h1 with h1 | h1
    · exact h2_not (mem_inter.mp (mem_inter.mp h1).2).1
    · exact h2_not (mem_inter.mp (mem_sdiff.mp h1).1).2
  have hd3 : Disjoint (S11 ∪ S10 ∪ S01) S00 := by
    rw [Finset.disjoint_left]; intro e h1 h2
    have h2_not : e ∉ M1.val ∪ M2.val := (mem_sdiff.mp h2).2
    rw [mem_union, not_or] at h2_not; rw [mem_union, mem_union] at h1
    rcases h1 with (h1 | h1) | h1
    · exact h2_not.1 (mem_inter.mp (mem_inter.mp h1).2).1
    · exact h2_not.1 (mem_inter.mp (mem_sdiff.mp h1).1).2
    · exact h2_not.2 (mem_inter.mp (mem_sdiff.mp h1).1).2
  have h_sum_split : ∑ e ∈ S, noCyclicFiveWeight3 G M1 M2 e =
      (∑ e ∈ S11, (1 / 9 : ℚ)) + (∑ e ∈ S10, (5 / 18 : ℚ)) + (∑ e ∈ S01, (5 / 18 : ℚ)) + (∑ e ∈ S00, (4 / 9 : ℚ)) := by
    nth_rw 1 [h_part]
    rw [Finset.sum_union hd3, Finset.sum_union hd2, Finset.sum_union hd1]
    congr 1
    · congr 1
      · congr 1
        · apply Finset.sum_congr rfl; intro e he
          have h12 : e ∈ M1.val ∧ e ∈ M2.val := mem_inter.mp (mem_inter.mp he).2
          simp only [noCyclicFiveWeight3, ite_eq_left h12]
        · apply Finset.sum_congr rfl; intro e he
          have heM1 : e ∈ M1.val := (mem_inter.mp (mem_sdiff.mp he).1).2
          have heM2 : e ∉ M2.val := (mem_sdiff.mp he).2
          have h12 : ¬(e ∈ M1.val ∧ e ∈ M2.val) := fun h => heM2 h.2
          simp only [noCyclicFiveWeight3, ite_eq_right h12, ite_eq_left (Or.inl heM1)]
      · apply Finset.sum_congr rfl; intro e he
        have heM2 : e ∈ M2.val := (mem_inter.mp (mem_sdiff.mp he).1).2
        have heM1 : e ∉ M1.val := (mem_sdiff.mp he).2
        have h12 : ¬(e ∈ M1.val ∧ e ∈ M2.val) := fun h => heM1 h.1
        simp only [noCyclicFiveWeight3, ite_eq_right h12, ite_eq_left (Or.inr heM2)]
    · apply Finset.sum_congr rfl; intro e he
      have heG : e ∈ G.edgeFinset := (mem_filter.mp (mem_sdiff.mp he).1).1
      have heU : e ∉ M1.val ∪ M2.val := (mem_sdiff.mp he).2
      rw [mem_union, not_or] at heU
      have h12 : ¬(e ∈ M1.val ∧ e ∈ M2.val) := fun h => heU.1 h.1
      have h_or : ¬(e ∈ M1.val ∨ e ∈ M2.val) := not_or.mpr ⟨heU.1, heU.2⟩
      simp only [noCyclicFiveWeight3, ite_eq_right h12, ite_eq_right h_or, ite_eq_left heG]
  have h_rew : (∑ e ∈ SimpleGraph.edgeBoundary G X, noCyclicFiveWeight3 G M1 M2 e) = ∑ e ∈ S, noCyclicFiveWeight3 G M1 M2 e := rfl
  rw [h_rew, h_sum_split, Finset.sum_const, Finset.sum_const, Finset.sum_const, Finset.sum_const,
    nsmul_eq_mul, nsmul_eq_mul, nsmul_eq_mul, nsmul_eq_mul]
  have h_a : crossingCard G M1.val X = S11.card + S10.card := by
    dsimp [crossingCard, S11, S10, S]
    have h_split : M1.val ∩ SimpleGraph.edgeBoundary G X = (SimpleGraph.edgeBoundary G X ∩ (M1.val ∩ M2.val)) ∪ ((SimpleGraph.edgeBoundary G X ∩ M1.val) \ M2.val) := by
      ext e; simp only [mem_inter, mem_union, mem_sdiff]; tauto
    rw [h_split, card_union_of_disjoint hd1]
  have h_b : crossingCard G M2.val X = S11.card + S01.card := by
    dsimp [crossingCard, S11, S01, S]
    have h_split : M2.val ∩ SimpleGraph.edgeBoundary G X = (SimpleGraph.edgeBoundary G X ∩ (M1.val ∩ M2.val)) ∪ ((SimpleGraph.edgeBoundary G X ∩ M2.val) \ M1.val) := by
      ext e; simp only [mem_inter, mem_union, mem_sdiff]; tauto
    have hd_temp : Disjoint (SimpleGraph.edgeBoundary G X ∩ (M1.val ∩ M2.val)) ((SimpleGraph.edgeBoundary G X ∩ M2.val) \ M1.val) := by
      rw [Finset.disjoint_left]; intro e h1 h2; exact (mem_sdiff.mp h2).2 (mem_inter.mp (mem_inter.mp h1).2).1
    rw [h_split, card_union_of_disjoint hd_temp]
  have h_k : (SimpleGraph.edgeBoundary G X).card = S11.card + S10.card + S01.card + S00.card := by
    have h1 : (SimpleGraph.edgeBoundary G X).card = (S11 ∪ S10 ∪ S01).card + S00.card := by
      have := card_union_of_disjoint hd3; dsimp [S] at h_part; rw [h_part]; exact this
    have h2 : (S11 ∪ S10 ∪ S01).card = (S11 ∪ S10).card + S01.card := card_union_of_disjoint hd2
    have h3 : (S11 ∪ S10).card = S11.card + S10.card := card_union_of_disjoint hd1
    omega
  have h_a_cast : (crossingCard G M1.val X : ℚ) = (S11.card : ℚ) + (S10.card : ℚ) := by push_cast [h_a]; rfl
  have h_b_cast : (crossingCard G M2.val X : ℚ) = (S11.card : ℚ) + (S01.card : ℚ) := by push_cast [h_b]; rfl
  have h_k_cast : ((SimpleGraph.edgeBoundary G X).card : ℚ) = (S11.card : ℚ) + (S10.card : ℚ) + (S01.card : ℚ) + (S00.card : ℚ) := by push_cast [h_k]; rfl
  rw [h_a_cast, h_b_cast, h_k_cast]
  ring

lemma noCyclicFiveWeight3_is_fractional (G : SimpleGraph V) [DecidableRel G.Adj]
    (hC : IsCubic G) (hOdd : OddBoundaryGeThree G) (hFive : FiveBoundaryMatchingBound G)
    (M1 M2 : Cubic.Matching.PerfectMatchingEdges G)
    (hM1_3 : ∀ X : Finset V, Odd X.card → (SimpleGraph.edgeBoundary G X).card = 3 → crossingCard G M1.val X = 1)
    (hM2_3 : ∀ X : Finset V, Odd X.card → (SimpleGraph.edgeBoundary G X).card = 3 → crossingCard G M2.val X = 1)
    (hM2_7 : ∀ X : Finset V, Odd X.card → (SimpleGraph.edgeBoundary G X).card = 7 → SimpleGraph.edgeBoundary G X ⊆ M1.val → crossingCard G M2.val X = 1) :
    Cubic.Matching.IsFractionalPerfectMatching G (noCyclicFiveWeight3 G M1 M2) := by
  classical
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro e he
    dsimp [noCyclicFiveWeight3]
    by_cases h12 : e ∈ M1.val ∧ e ∈ M2.val
    · simp only [ite_eq_left h12]; constructor <;> linarith
    · by_cases h_or : e ∈ M1.val ∨ e ∈ M2.val
      · simp only [ite_eq_right h12, ite_eq_left h_or]; constructor <;> linarith
      · simp only [ite_eq_right h12, ite_eq_right h_or, ite_eq_left he]; constructor <;> linarith
  · intro e he
    dsimp [noCyclicFiveWeight3]
    have h1 : e ∉ M1.val := fun h => he (M1.property.1 h)
    have h2 : e ∉ M2.val := fun h => he (M2.property.1 h)
    have h12 : ¬(e ∈ M1.val ∧ e ∈ M2.val) := fun h => h1 h.1
    have h_or : ¬(e ∈ M1.val ∨ e ∈ M2.val) := not_or.mpr ⟨h1, h2⟩
    simp only [ite_eq_right h12, ite_eq_right h_or, ite_eq_right he]
  · intro v
    dsimp [SimpleGraph.incident]
    obtain ⟨e1, he1⟩ : ∃ e1, (M1.val.filter (fun e => v ∈ e)) = {e1} := by
      have := M1.property.2 v; rw [card_eq_one] at this; exact this
    obtain ⟨e2, he2⟩ : ∃ e2, (M2.val.filter (fun e => v ∈ e)) = {e2} := by
      have := M2.property.2 v; rw [card_eq_one] at this; exact this
    have he1_in : e1 ∈ M1.val ∧ v ∈ e1 := by
      have : e1 ∈ {e1} := mem_singleton_self e1; rw [← he1] at this; exact mem_filter.mp this
    have he2_in : e2 ∈ M2.val ∧ v ∈ e2 := by
      have : e2 ∈ {e2} := mem_singleton_self e2; rw [← he2] at this; exact mem_filter.mp this
    by_cases he12_eq : e1 = e2
    · -- The matching edges coincide
      have he1_M2 : e1 ∈ M2.val := by rw [he12_eq]; exact he2_in.1
      have h_inc_split : (G.edgeFinset.filter (fun e => v ∈ e)) =
          {e1} ∪ ((G.edgeFinset.filter (fun e => v ∈ e)) \ {e1}) := by
        ext e; simp only [mem_filter, mem_union, mem_singleton, mem_sdiff]
        constructor
        · intro he; by_cases h : e = e1; exact Or.inl h; exact Or.inr ⟨he, h⟩
        · rintro (rfl | ⟨he, _⟩); exact ⟨M1.property.1 he1_in.1, he1_in.2⟩; exact he
      have hd : Disjoint ({e1} : Finset (Sym2 V)) ((G.edgeFinset.filter (fun e => v ∈ e)) \ {e1}) := disjoint_sdiff_self_right
      rw [h_inc_split, Finset.sum_union hd]
      have h1 : (∑ e ∈ ({e1} : Finset (Sym2 V)), noCyclicFiveWeight3 G M1 M2 e) = 1 / 9 := by
        dsimp [noCyclicFiveWeight3]; simp only [Finset.sum_singleton, ite_eq_left (And.intro he1_in.1 he1_M2)]
      have h2 : (∑ e ∈ (G.edgeFinset.filter (fun e => v ∈ e)) \ {e1}, noCyclicFiveWeight3 G M1 M2 e) = 8 / 9 := by
        have h_each : ∀ e ∈ (G.edgeFinset.filter (fun e => v ∈ e)) \ {e1}, noCyclicFiveWeight3 G M1 M2 e = 4 / 9 := by
          intro e he; simp only [mem_sdiff, mem_filter, mem_singleton] at he
          have he_not1 : e ∉ M1.val := by
            intro h; have : e ∈ M1.val.filter (fun e => v ∈ e) := mem_filter.mpr ⟨h, he.1.2⟩
            rw [he1, mem_singleton] at this; exact he.2 this
          have he_not2 : e ∉ M2.val := by
            intro h; have : e ∈ M2.val.filter (fun e => v ∈ e) := mem_filter.mpr ⟨h, he.1.2⟩
            rw [he2, he12_eq.symm, mem_singleton] at this; exact he.2 this
          have he_not12 : ¬(e ∈ M1.val ∧ e ∈ M2.val) := fun h => he_not1 h.1
          have he_not_or : ¬(e ∈ M1.val ∨ e ∈ M2.val) := not_or.mpr ⟨he_not1, he_not2⟩
          dsimp [noCyclicFiveWeight3]
          simp only [ite_eq_right he_not12, ite_eq_right he_not_or, ite_eq_left he.1.1]
        rw [Finset.sum_congr rfl h_each, Finset.sum_const, nsmul_eq_mul]
        have h_diff_card : ((G.edgeFinset.filter (fun e => v ∈ e)) \ {e1}).card = 2 := by
          have h_sub : ({e1} : Finset (Sym2 V)) ⊆ G.edgeFinset.filter (fun e => v ∈ e) := by
            simp only [singleton_subset_iff, mem_filter]; exact ⟨M1.property.1 he1_in.1, he1_in.2⟩
          have h_card := hC v
          dsimp [SimpleGraph.incident] at h_card
          have h2 := Finset.card_sdiff_add_card_eq_card h_sub
          have hs1 : ({e1} : Finset (Sym2 V)).card = 1 := Finset.card_singleton _
          omega
        rw [h_diff_card]; norm_num
      rw [h1, h2]; norm_num
    · -- The matching edges differ
      have he1_not2 : e1 ∉ M2.val := by
        intro h; have : e1 ∈ M2.val.filter (fun e => v ∈ e) := mem_filter.mpr ⟨h, he1_in.2⟩
        rw [he2, mem_singleton] at this; exact he12_eq this
      have he2_not1 : e2 ∉ M1.val := by
        intro h; have : e2 ∈ M1.val.filter (fun e => v ∈ e) := mem_filter.mpr ⟨h, he2_in.2⟩
        rw [he1, mem_singleton] at this; exact Ne.symm he12_eq this
      have h_inc_split : (G.edgeFinset.filter (fun e => v ∈ e)) =
          {e1, e2} ∪ ((G.edgeFinset.filter (fun e => v ∈ e)) \ {e1, e2}) := by
        ext e; simp only [mem_filter, mem_union, mem_singleton, mem_insert, mem_sdiff]
        constructor
        · intro he; by_cases h : e = e1; exact Or.inl (Or.inl h); by_cases h' : e = e2; exact Or.inl (Or.inr h'); exact Or.inr ⟨he, not_or.mpr ⟨h, h'⟩⟩
        · rintro ((rfl | rfl) | ⟨he, _⟩); exact ⟨M1.property.1 he1_in.1, he1_in.2⟩; exact ⟨M2.property.1 he2_in.1, he2_in.2⟩; exact he
      have hd1 : Disjoint ({e1} : Finset (Sym2 V)) {e2} := by
        simp only [Finset.disjoint_singleton_left, mem_singleton]; exact he12_eq
      have hd2 : Disjoint ({e1, e2} : Finset (Sym2 V)) ((G.edgeFinset.filter (fun e => v ∈ e)) \ {e1, e2}) := disjoint_sdiff_self_right
      have h_pair_split : ({e1, e2} : Finset (Sym2 V)) = {e1} ∪ {e2} := rfl
      rw [h_inc_split, Finset.sum_union hd2, h_pair_split, Finset.sum_union hd1]
      have h1 : noCyclicFiveWeight3 G M1 M2 e1 = 5 / 18 := by
        dsimp [noCyclicFiveWeight3]
        simp only [ite_eq_right (fun h : e1 ∈ M1.val ∧ e1 ∈ M2.val => he1_not2 h.2), ite_eq_left (Or.inl he1_in.1)]
      have h2 : noCyclicFiveWeight3 G M1 M2 e2 = 5 / 18 := by
        dsimp [noCyclicFiveWeight3]
        simp only [ite_eq_right (fun h : e2 ∈ M1.val ∧ e2 ∈ M2.val => he2_not1 h.1), ite_eq_left (Or.inr he2_in.1)]
      have h3 : (∑ e ∈ (G.edgeFinset.filter (fun e => v ∈ e)) \ {e1, e2}, noCyclicFiveWeight3 G M1 M2 e) = 4 / 9 := by
        have h_each : ∀ e ∈ (G.edgeFinset.filter (fun e => v ∈ e)) \ {e1, e2}, noCyclicFiveWeight3 G M1 M2 e = 4 / 9 := by
          intro e he; simp only [mem_sdiff, mem_filter, mem_insert, mem_singleton, not_or] at he
          have he_not1 : e ∉ M1.val := by
            intro h; have : e ∈ M1.val.filter (fun e => v ∈ e) := mem_filter.mpr ⟨h, he.1.2⟩
            rw [he1, mem_singleton] at this; exact he.2.1 this
          have he_not2 : e ∉ M2.val := by
            intro h; have : e ∈ M2.val.filter (fun e => v ∈ e) := mem_filter.mpr ⟨h, he.1.2⟩
            rw [he2, mem_singleton] at this; exact he.2.2 this
          have he_not12 : ¬(e ∈ M1.val ∧ e ∈ M2.val) := fun h => he_not1 h.1
          have he_not_or : ¬(e ∈ M1.val ∨ e ∈ M2.val) := not_or.mpr ⟨he_not1, he_not2⟩
          dsimp [noCyclicFiveWeight3]
          simp only [ite_eq_right he_not12, ite_eq_right he_not_or, ite_eq_left he.1.1]
        rw [Finset.sum_congr rfl h_each, Finset.sum_const, nsmul_eq_mul]
        have h_diff_card : ((G.edgeFinset.filter (fun e => v ∈ e)) \ {e1, e2}).card = 1 := by
          have h_sub : ({e1, e2} : Finset (Sym2 V)) ⊆ G.edgeFinset.filter (fun e => v ∈ e) := by
            simp only [insert_subset_iff, singleton_subset_iff, mem_filter]
            exact ⟨⟨M1.property.1 he1_in.1, he1_in.2⟩, ⟨M2.property.1 he2_in.1, he2_in.2⟩⟩
          have h_card := hC v
          dsimp [SimpleGraph.incident] at h_card
          have h2 := Finset.card_sdiff_add_card_eq_card h_sub
          have hs2 : ({e1, e2} : Finset (Sym2 V)).card = 2 := Finset.card_pair he12_eq
          omega
        rw [h_diff_card]; norm_num
      have : ({e1, e2} : Finset (Sym2 V)) = {e1} ∪ {e2} := rfl
      simp only [Finset.sum_singleton, h1, h2]
      rw [← this, h3]; norm_num
  · intro X hX
    rw [noCyclicFiveWeight3_boundary_eval]
    have hk_odd := odd_boundary_of_odd G hC X hX
    have ha_odd := odd_crossingCard_of_odd G M1 X hX
    have hb_odd := odd_crossingCard_of_odd G M2 X hX
    have ha_le : crossingCard G M1.val X ≤ (SimpleGraph.edgeBoundary G X).card := card_le_card inter_subset_right
    have hb_le : crossingCard G M2.val X ≤ (SimpleGraph.edgeBoundary G X).card := card_le_card inter_subset_right
    have hk_ge3 : 3 ≤ (SimpleGraph.edgeBoundary G X).card := hOdd X hX
    by_cases hk3 : (SimpleGraph.edgeBoundary G X).card = 3
    · have ha1 := hM1_3 X hX hk3
      have hb1 := hM2_3 X hX hk3
      rw [hk3, ha1, hb1]; norm_num
    · by_cases hk5 : (SimpleGraph.edgeBoundary G X).card = 5
      · have ha_le3 := hFive M1 X hX hk5
        have hb_le3 := hFive M2 X hX hk5
        have h_nat : 8 * (SimpleGraph.edgeBoundary G X).card ≥ 3 * (crossingCard G M1.val X + crossingCard G M2.val X) + 18 := by
          omega
        have h_cast : 8 * ((SimpleGraph.edgeBoundary G X).card : ℚ) ≥ 3 * ((crossingCard G M1.val X : ℚ) + (crossingCard G M2.val X : ℚ)) + 18 := by
          exact_mod_cast h_nat
        linarith
      · by_cases hk7 : (SimpleGraph.edgeBoundary G X).card = 7
        · by_cases ha7 : crossingCard G M1.val X = 7
          · have h_eq : SimpleGraph.edgeBoundary G X = M1.val ∩ SimpleGraph.edgeBoundary G X :=
              (Finset.eq_of_subset_of_card_le inter_subset_right (by dsimp [crossingCard] at ha7; rw [hk7, ha7])).symm
            have h_sub : SimpleGraph.edgeBoundary G X ⊆ M1.val := by rw [h_eq]; exact inter_subset_left
            have hb1 := hM2_7 X hX hk7 h_sub
            rw [hk7, ha7, hb1]; norm_num
          · have ha_mod := Nat.odd_iff.mp ha_odd
            have hb_mod := Nat.odd_iff.mp hb_odd
            have h_nat : 8 * (SimpleGraph.edgeBoundary G X).card ≥ 3 * (crossingCard G M1.val X + crossingCard G M2.val X) + 18 := by
              omega
            have h_cast : 8 * ((SimpleGraph.edgeBoundary G X).card : ℚ) ≥ 3 * ((crossingCard G M1.val X : ℚ) + (crossingCard G M2.val X : ℚ)) + 18 := by
              exact_mod_cast h_nat
            linarith
        · have hk_mod := Nat.odd_iff.mp hk_odd
          have h_nat : 8 * (SimpleGraph.edgeBoundary G X).card ≥ 3 * (crossingCard G M1.val X + crossingCard G M2.val X) + 18 := by
            omega
          have h_cast : 8 * ((SimpleGraph.edgeBoundary G X).card : ℚ) ≥ 3 * ((crossingCard G M1.val X : ℚ) + (crossingCard G M2.val X : ℚ)) + 18 := by
            exact_mod_cast h_nat
          linarith

/-- Target E headline theorem: The 149/189 bound without cyclic 5-boundaries. -/
theorem no_cyclic_five_149_189 (G : SimpleGraph V) [DecidableRel G.Adj]
    (hC : IsCubic G) (hOdd : OddBoundaryGeThree G) (hFive : FiveBoundaryMatchingBound G) :
    ∃ M1 M2 M3 : Cubic.Matching.PerfectMatchingEdges G,
      189 * covered3Card G M1 M2 M3 ≥ 149 * G.edgeFinset.card := by
  classical
  obtain ⟨M1, M2, h_KKN, hM1_3, hM2_3, hM2_7⟩ := noCyclicFive_pair G hC hOdd hFive
  have hw3 := noCyclicFiveWeight3_is_fractional G hC hOdd hFive M1 M2 hM1_3 hM2_3 hM2_7
  let c : Sym2 V → ℚ := fun e => if e ∈ G.edgeFinset \ (M1.val ∪ M2.val) then 1 else 0
  obtain ⟨M3, h_obj, _⟩ := edmonds_weighted_rounding G (noCyclicFiveWeight3 G M1 M2) hw3 c
  refine ⟨M1, M2, M3, ?_⟩
  have h_obj_M3 : objective c G M3 = ((M3.val \ (M1.val ∪ M2.val)).card : ℚ) := by
    dsimp [objective, c]
    have h_eq : (∑ e ∈ M3.val, if e ∈ G.edgeFinset \ (M1.val ∪ M2.val) then (1 : ℚ) else 0) =
        ∑ e ∈ M3.val \ (M1.val ∪ M2.val), (1 : ℚ) := by
      rw [← Finset.sum_filter]
      apply Finset.sum_congr
      · ext e; simp only [mem_filter, mem_sdiff]; constructor; rintro ⟨heM3, _, heU⟩; exact ⟨heM3, heU⟩; rintro ⟨heM3, heU⟩; exact ⟨heM3, M3.property.1 heM3, heU⟩
      · intros; rfl
    rw [h_eq, Finset.sum_const, nsmul_eq_mul, mul_one]
  have h_avg : (∑ e ∈ G.edgeFinset, c e * noCyclicFiveWeight3 G M1 M2 e) =
      ((G.edgeFinset.card - matchingUnionCard G M1 M2 : ℕ) : ℚ) * (4 / 9) := by
    dsimp [c, noCyclicFiveWeight3, matchingUnionCard]
    have h_term : ∀ e ∈ G.edgeFinset,
        (if e ∈ G.edgeFinset \ (M1.val ∪ M2.val) then (1 : ℚ) else 0) *
        (if e ∈ M1.val ∧ e ∈ M2.val then 1 / 9 else if e ∈ M1.val ∨ e ∈ M2.val then 5 / 18 else if e ∈ G.edgeFinset then 4 / 9 else 0) =
        (if e ∈ G.edgeFinset \ (M1.val ∪ M2.val) then (4 / 9 : ℚ) else 0) := by
      intro e he
      by_cases heU : e ∈ M1.val ∪ M2.val
      · have h_not : e ∉ G.edgeFinset \ (M1.val ∪ M2.val) := fun h => (mem_sdiff.mp h).2 heU
        simp only [ite_eq_right h_not, zero_mul]
      · have h_in : e ∈ G.edgeFinset \ (M1.val ∪ M2.val) := mem_sdiff.mpr ⟨he, heU⟩
        have heM1 : e ∉ M1.val := fun h => heU (mem_union_left M2.val h)
        have heM2 : e ∉ M2.val := fun h => heU (mem_union_right M1.val h)
        have he12 : ¬(e ∈ M1.val ∧ e ∈ M2.val) := fun h => heM1 h.1
        have he_or : ¬(e ∈ M1.val ∨ e ∈ M2.val) := not_or.mpr ⟨heM1, heM2⟩
        simp only [ite_eq_left h_in, ite_eq_right he12, ite_eq_right he_or, ite_eq_left he, one_mul]
    have h_sum_rew : (∑ e ∈ G.edgeFinset,
        (if e ∈ G.edgeFinset \ (M1.val ∪ M2.val) then (1 : ℚ) else 0) *
        (if e ∈ M1.val ∧ e ∈ M2.val then 1 / 9 else if e ∈ M1.val ∨ e ∈ M2.val then 5 / 18 else if e ∈ G.edgeFinset then 4 / 9 else 0)) =
        ∑ e ∈ G.edgeFinset, (if e ∈ G.edgeFinset \ (M1.val ∪ M2.val) then (4 / 9 : ℚ) else 0) :=
      Finset.sum_congr rfl h_term
    rw [h_sum_rew, ← Finset.sum_filter, Finset.filter_mem_eq_inter,
      inter_eq_right.mpr sdiff_subset, Finset.sum_const, nsmul_eq_mul]
    have h_sub : M1.val ∪ M2.val ⊆ G.edgeFinset := by
      intro e he; simp only [mem_union] at he; rcases he with he1 | he2; exact M1.property.1 he1; exact M2.property.1 he2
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
    push_cast [h_cov]; rfl
  have h_sub_le : matchingUnionCard G M1 M2 ≤ G.edgeFinset.card := by
    dsimp [matchingUnionCard]
    have h_sub : M1.val ∪ M2.val ⊆ G.edgeFinset := by
      intro e he; simp only [mem_union] at he; rcases he with he1 | he2; exact M1.property.1 he1; exact M2.property.1 he2
    exact card_le_card h_sub
  have h_sub_cast : (((G.edgeFinset.card - matchingUnionCard G M1 M2 : ℕ) : ℚ)) =
      (G.edgeFinset.card : ℚ) - (matchingUnionCard G M1 M2 : ℚ) := Nat.cast_sub h_sub_le
  have h_cov_ge : (covered3Card G M1 M2 M3 : ℚ) ≥
      (matchingUnionCard G M1 M2 : ℚ) + (((G.edgeFinset.card - matchingUnionCard G M1 M2 : ℕ) : ℚ)) * (4 / 9) := by
    linarith [h_obj, h_cov_cast]
  rw [h_sub_cast] at h_cov_ge
  have h_nine : 9 * (covered3Card G M1 M2 M3 : ℚ) ≥
      5 * (matchingUnionCard G M1 M2 : ℚ) + 4 * (G.edgeFinset.card : ℚ) := by
    linarith [h_cov_ge]
  have h_nine_nat : 9 * covered3Card G M1 M2 M3 ≥ 5 * matchingUnionCard G M1 M2 + 4 * G.edgeFinset.card := by
    exact_mod_cast h_nine
  exact no_cyclic_five_arithmetic (matchingUnionCard G M1 M2) G.edgeFinset.card (covered3Card G M1 M2 M3) h_KKN h_nine_nat

end SnarkBounds
