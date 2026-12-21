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
public import SnarkBounds.StructuralBoundary
public import Cubic.Matching.External.Edmonds
public import Cubic.Basic

@[expose] public section


open Finset SimpleGraph

namespace SnarkBounds

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The Kaiser--Kral--Norine three-matching weight vector w3. -/
def kknThirdWeight (G : SimpleGraph V) [DecidableRel G.Adj]
    (M1 M2 : Cubic.Matching.PerfectMatchingEdges G) (e : Sym2 V) : ℚ :=
  if e ∈ M1.val ∧ e ∈ M2.val then 1 / 7
  else if e ∈ M1.val ∨ e ∈ M2.val then 2 / 7
  else if e ∈ G.edgeFinset then 3 / 7
  else 0

/-- Algebraic evaluation of kknThirdWeight on an edge boundary. -/
lemma kknThirdWeight_boundary_eval (G : SimpleGraph V) [DecidableRel G.Adj]
    (M1 M2 : Cubic.Matching.PerfectMatchingEdges G) (X : Finset V) :
    (∑ e ∈ (SimpleGraph.edgeBoundary G X), (kknThirdWeight G M1 M2) e) =
      (3 * ((SimpleGraph.edgeBoundary G X).card : ℚ) - (crossingCard G M1.val X : ℚ) - (crossingCard G M2.val X : ℚ)) / 7 := by
  classical
  let S := SimpleGraph.edgeBoundary G X
  let S11 := S ∩ (M1.val ∩ M2.val)
  let S10 := (S ∩ M1.val) \ M2.val
  let S01 := (S ∩ M2.val) \ M1.val
  let S00 := S \ (M1.val ∪ M2.val)
  have h_part : S = S11 ∪ S10 ∪ S01 ∪ S00 := by
    ext e; simp only [S, S11, S10, S01, S00, mem_union, mem_inter, mem_sdiff]
    constructor
    · intro he
      by_cases h1 : e ∈ M1.val <;> by_cases h2 : e ∈ M2.val
      · exact Or.inl (Or.inl (Or.inl ⟨he, ⟨h1, h2⟩⟩))
      · exact Or.inl (Or.inl (Or.inr ⟨⟨he, h1⟩, h2⟩))
      · exact Or.inl (Or.inr ⟨⟨he, h2⟩, h1⟩)
      · exact Or.inr ⟨he, fun h => by rcases h with h | h <;> contradiction⟩
    · rintro (((⟨he, _⟩ | ⟨⟨he, _⟩, _⟩) | ⟨⟨he, _⟩, _⟩) | ⟨he, _⟩) <;> exact he
  have hd1 : Disjoint S11 S10 := by
    rw [Finset.disjoint_left]; intro e h1 h2
    have h1_in : e ∈ M2.val := (mem_inter.mp (mem_inter.mp h1).2).2
    have h2_not : e ∉ M2.val := (mem_sdiff.mp h2).2
    exact h2_not h1_in
  have hd2 : Disjoint (S11 ∪ S10) S01 := by
    rw [Finset.disjoint_left]; intro e h1 h2
    rw [mem_union] at h1
    have h2_not : e ∉ M1.val := (mem_sdiff.mp h2).2
    rcases h1 with h1 | h1
    · have h1_in : e ∈ M1.val := (mem_inter.mp (mem_inter.mp h1).2).1
      exact h2_not h1_in
    · have h1_in : e ∈ M1.val := (mem_inter.mp (mem_sdiff.mp h1).1).2
      exact h2_not h1_in
  have hd3 : Disjoint (S11 ∪ S10 ∪ S01) S00 := by
    rw [Finset.disjoint_left]; intro e h1 h2
    have h2_not : e ∉ M1.val ∪ M2.val := (mem_sdiff.mp h2).2
    rw [mem_union, not_or] at h2_not
    rw [mem_union, mem_union] at h1
    rcases h1 with (h1 | h1) | h1
    · have h1_in : e ∈ M1.val := (mem_inter.mp (mem_inter.mp h1).2).1
      exact h2_not.1 h1_in
    · have h1_in : e ∈ M1.val := (mem_inter.mp (mem_sdiff.mp h1).1).2
      exact h2_not.1 h1_in
    · have h1_in : e ∈ M2.val := (mem_inter.mp (mem_sdiff.mp h1).1).2
      exact h2_not.2 h1_in
  have h_sum_split : ∑ e ∈ S, kknThirdWeight G M1 M2 e =
      (∑ e ∈ S11, (1 / 7 : ℚ)) + (∑ e ∈ S10, (2 / 7 : ℚ)) + (∑ e ∈ S01, (2 / 7 : ℚ)) + (∑ e ∈ S00, (3 / 7 : ℚ)) := by
    nth_rw 1 [h_part]
    rw [Finset.sum_union hd3, Finset.sum_union hd2, Finset.sum_union hd1]
    congr 1
    · congr 1
      · congr 1
        · apply Finset.sum_congr rfl; intro e he
          have h12 : e ∈ M1.val ∧ e ∈ M2.val := mem_inter.mp (mem_inter.mp he).2
          simp only [kknThirdWeight, ite_eq_left h12]
        · apply Finset.sum_congr rfl; intro e he
          have heM1 : e ∈ M1.val := (mem_inter.mp (mem_sdiff.mp he).1).2
          have heM2 : e ∉ M2.val := (mem_sdiff.mp he).2
          have h12 : ¬(e ∈ M1.val ∧ e ∈ M2.val) := fun h => heM2 h.2
          simp only [kknThirdWeight, ite_eq_right h12, ite_eq_left (Or.inl heM1)]
      · apply Finset.sum_congr rfl; intro e he
        have heM2 : e ∈ M2.val := (mem_inter.mp (mem_sdiff.mp he).1).2
        have heM1 : e ∉ M1.val := (mem_sdiff.mp he).2
        have h12 : ¬(e ∈ M1.val ∧ e ∈ M2.val) := fun h => heM1 h.1
        simp only [kknThirdWeight, ite_eq_right h12, ite_eq_left (Or.inr heM2)]
    · apply Finset.sum_congr rfl; intro e he
      have heG : e ∈ G.edgeFinset := (mem_filter.mp (mem_sdiff.mp he).1).1
      have heU : e ∉ M1.val ∪ M2.val := (mem_sdiff.mp he).2
      rw [mem_union, not_or] at heU
      have h12 : ¬(e ∈ M1.val ∧ e ∈ M2.val) := fun h => heU.1 h.1
      have hU_or : ¬(e ∈ M1.val ∨ e ∈ M2.val) := by
        intro h; rcases h with h1 | h2; exact heU.1 h1; exact heU.2 h2
      simp only [kknThirdWeight, ite_eq_right h12, ite_eq_right hU_or, ite_eq_left heG]
  have h_rew : (∑ e ∈ SimpleGraph.edgeBoundary G X, kknThirdWeight G M1 M2 e) = ∑ e ∈ S, kknThirdWeight G M1 M2 e := rfl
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
      rw [Finset.disjoint_left]; intro e h1 h2
      have h1_in : e ∈ M1.val := (mem_inter.mp (mem_inter.mp h1).2).1
      have h2_not : e ∉ M1.val := (mem_sdiff.mp h2).2
      exact h2_not h1_in
    rw [h_split, card_union_of_disjoint hd_temp]
  have h_k : (SimpleGraph.edgeBoundary G X).card = S11.card + S10.card + S01.card + S00.card := by
    have h1 : (SimpleGraph.edgeBoundary G X).card = (S11 ∪ S10 ∪ S01).card + S00.card := by
      have := card_union_of_disjoint hd3
      dsimp [S] at h_part
      rw [h_part]
      exact this
    have h2 : (S11 ∪ S10 ∪ S01).card = (S11 ∪ S10).card + S01.card := card_union_of_disjoint hd2
    have h3 : (S11 ∪ S10).card = S11.card + S10.card := card_union_of_disjoint hd1
    omega
  have h_a_cast : (crossingCard G M1.val X : ℚ) = (S11.card : ℚ) + (S10.card : ℚ) := by push_cast [h_a]; rfl
  have h_b_cast : (crossingCard G M2.val X : ℚ) = (S11.card : ℚ) + (S01.card : ℚ) := by push_cast [h_b]; rfl
  have h_k_cast : ((SimpleGraph.edgeBoundary G X).card : ℚ) = (S11.card : ℚ) + (S10.card : ℚ) + (S01.card : ℚ) + (S00.card : ℚ) := by push_cast [h_k]; rfl
  rw [h_a_cast, h_b_cast, h_k_cast]
  ring

lemma kknThirdWeight_is_fractional (G : SimpleGraph V) [DecidableRel G.Adj]
    (hC : IsCubic G) (hOdd : OddBoundaryGeThree G)
    (M1 M2 : Cubic.Matching.PerfectMatchingEdges G)
    (hM1_3 : ∀ X : Finset V, Odd X.card → (SimpleGraph.edgeBoundary G X).card = 3 → crossingCard G M1.val X = 1)
    (hM2_3 : ∀ X : Finset V, Odd X.card → (SimpleGraph.edgeBoundary G X).card = 3 → crossingCard G M2.val X = 1)
    (hM2_5 : ∀ X : Finset V, Odd X.card → (SimpleGraph.edgeBoundary G X).card = 5 → SimpleGraph.edgeBoundary G X ⊆ M1.val → crossingCard G M2.val X = 1) :
    Cubic.Matching.IsFractionalPerfectMatching G (kknThirdWeight G M1 M2) := by
  classical
  refine ⟨?_, ?_, ?_, ?_⟩
  · -- Bounds on edges: 0 <= w(e) <= 1
    intro e he
    dsimp [kknThirdWeight]
    by_cases he12 : e ∈ M1.val ∧ e ∈ M2.val
    · simp only [ite_eq_left he12]; constructor <;> linarith
    · by_cases heU : e ∈ M1.val ∨ e ∈ M2.val
      · simp only [ite_eq_right he12, ite_eq_left heU]; constructor <;> linarith
      · simp only [ite_eq_right he12, ite_eq_right heU, ite_eq_left he]; constructor <;> linarith
  · -- Outside G.edgeFinset: w(e) = 0
    intro e he
    dsimp [kknThirdWeight]
    have he1 : e ∉ M1.val := fun h => he (M1.property.1 h)
    have he2 : e ∉ M2.val := fun h => he (M2.property.1 h)
    have he12 : ¬(e ∈ M1.val ∧ e ∈ M2.val) := fun h => he1 h.1
    have heU : ¬(e ∈ M1.val ∨ e ∈ M2.val) := by
      intro h; rcases h with h1 | h2; exact he1 h1; exact he2 h2
    simp only [ite_eq_right he12, ite_eq_right heU, ite_eq_right he]
  · -- Vertex incidence sum = 1
    intro v
    obtain ⟨e1, he1⟩ : ∃ e1, (M1.val.filter (fun e => v ∈ e)) = {e1} := by
      have := M1.property.2 v; rw [card_eq_one] at this; exact this
    obtain ⟨e2, he2⟩ : ∃ e2, (M2.val.filter (fun e => v ∈ e)) = {e2} := by
      have := M2.property.2 v; rw [card_eq_one] at this; exact this
    have he1_in : e1 ∈ M1.val ∧ v ∈ e1 := by
      have : e1 ∈ {e1} := mem_singleton_self e1; rw [← he1] at this; exact mem_filter.mp this
    have he2_in : e2 ∈ M2.val ∧ v ∈ e2 := by
      have : e2 ∈ {e2} := mem_singleton_self e2; rw [← he2] at this; exact mem_filter.mp this
    have h_card : (G.edgeFinset.filter (fun e => v ∈ e)).card = 3 := hC v
    dsimp [SimpleGraph.incident]
    by_cases he12_eq : e1 = e2
    · -- Case: e1 = e2 ∈ M1 ∩ M2
      have he12_in : e1 ∈ M1.val ∧ e1 ∈ M2.val := ⟨he1_in.1, he12_eq ▸ he2_in.1⟩
      have h_inc_split : (G.edgeFinset.filter (fun e => v ∈ e)) =
          {e1} ∪ ((G.edgeFinset.filter (fun e => v ∈ e)) \ {e1}) := by
        ext e; simp only [mem_filter, mem_union, mem_singleton, mem_sdiff]
        constructor
        · intro he; by_cases h : e = e1; exact Or.inl h; exact Or.inr ⟨he, h⟩
        · rintro (rfl | ⟨he, _⟩); exact ⟨M1.property.1 he1_in.1, he1_in.2⟩; exact he
      have hd : Disjoint ({e1} : Finset (Sym2 V)) ((G.edgeFinset.filter (fun e => v ∈ e)) \ {e1}) := disjoint_sdiff_self_right
      rw [h_inc_split, Finset.sum_union hd]
      have h1 : kknThirdWeight G M1 M2 e1 = 1 / 7 := by
        dsimp [kknThirdWeight]
        simp only [ite_eq_left he12_in]
      have h2 : (∑ e ∈ (G.edgeFinset.filter (fun e => v ∈ e)) \ {e1}, kknThirdWeight G M1 M2 e) = 6 / 7 := by
        have h_each : ∀ e ∈ (G.edgeFinset.filter (fun e => v ∈ e)) \ {e1}, kknThirdWeight G M1 M2 e = 3 / 7 := by
          intro e he
          simp only [mem_sdiff, mem_filter, mem_singleton] at he
          have he_not1 : e ∉ M1.val := by
            intro h; have : e ∈ M1.val.filter (fun e => v ∈ e) := mem_filter.mpr ⟨h, he.1.2⟩
            rw [he1, mem_singleton] at this; exact he.2 this
          have he_not2 : e ∉ M2.val := by
            intro h; have : e ∈ M2.val.filter (fun e => v ∈ e) := mem_filter.mpr ⟨h, he.1.2⟩
            rw [he2, mem_singleton] at this; rw [he12_eq] at he; exact he.2 this
          have he_not12 : ¬(e ∈ M1.val ∧ e ∈ M2.val) := fun h => he_not1 h.1
          have he_notU : ¬(e ∈ M1.val ∨ e ∈ M2.val) := by
            intro h; rcases h with h1 | h2; exact he_not1 h1; exact he_not2 h2
          dsimp [kknThirdWeight]
          simp only [ite_eq_right he_not12, ite_eq_right he_notU, ite_eq_left he.1.1]
        rw [Finset.sum_congr rfl h_each, Finset.sum_const, nsmul_eq_mul]
        have h_diff_card : ((G.edgeFinset.filter (fun e => v ∈ e)) \ {e1}).card = 2 := by
          have h_sub : ({e1} : Finset (Sym2 V)) ⊆ G.edgeFinset.filter (fun e => v ∈ e) := by
            simp only [singleton_subset_iff, mem_filter]; exact ⟨M1.property.1 he1_in.1, he1_in.2⟩
          have h2 := Finset.card_sdiff_add_card_eq_card h_sub
          have hs1 : ({e1} : Finset (Sym2 V)).card = 1 := Finset.card_singleton _
          omega
        rw [h_diff_card]
        norm_num
      simp only [Finset.sum_singleton, h1, h2]
      norm_num
    · -- Case: e1 ≠ e2
      have he1_not2 : e1 ∉ M2.val := by
        intro h; have : e1 ∈ M2.val.filter (fun e => v ∈ e) := mem_filter.mpr ⟨h, he1_in.2⟩
        rw [he2, mem_singleton] at this; exact he12_eq this
      have he2_not1 : e2 ∉ M1.val := by
        intro h; have : e2 ∈ M1.val.filter (fun e => v ∈ e) := mem_filter.mpr ⟨h, he2_in.2⟩
        rw [he1, mem_singleton] at this; exact he12_eq this.symm
      have h_inc_split : (G.edgeFinset.filter (fun e => v ∈ e)) =
          {e1, e2} ∪ ((G.edgeFinset.filter (fun e => v ∈ e)) \ {e1, e2}) := by
        ext e; simp only [mem_filter, mem_union, mem_singleton, mem_insert, mem_sdiff]
        constructor
        · intro he; by_cases h : e = e1; exact Or.inl (Or.inl h); by_cases h' : e = e2; exact Or.inl (Or.inr h'); exact Or.inr ⟨he, not_or.mpr ⟨h, h'⟩⟩
        · rintro ((rfl | rfl) | ⟨he, _⟩)
          · exact ⟨M1.property.1 he1_in.1, he1_in.2⟩
          · exact ⟨M2.property.1 he2_in.1, he2_in.2⟩
          · exact he
      have hd1 : Disjoint ({e1} : Finset (Sym2 V)) {e2} := by
        simp only [Finset.disjoint_singleton_left, mem_singleton]; exact he12_eq
      have hd2 : Disjoint ({e1, e2} : Finset (Sym2 V)) ((G.edgeFinset.filter (fun e => v ∈ e)) \ {e1, e2}) := disjoint_sdiff_self_right
      have h_pair_split : ({e1, e2} : Finset (Sym2 V)) = {e1} ∪ {e2} := rfl
      rw [h_inc_split, Finset.sum_union hd2, h_pair_split, Finset.sum_union hd1]
      have h1 : kknThirdWeight G M1 M2 e1 = 2 / 7 := by
        dsimp [kknThirdWeight]
        simp only [ite_eq_right (fun h : e1 ∈ M1.val ∧ e1 ∈ M2.val => he1_not2 h.2), ite_eq_left (Or.inl he1_in.1)]
      have h2 : kknThirdWeight G M1 M2 e2 = 2 / 7 := by
        dsimp [kknThirdWeight]
        simp only [ite_eq_right (fun h : e2 ∈ M1.val ∧ e2 ∈ M2.val => he2_not1 h.1), ite_eq_left (Or.inr he2_in.1)]
      have h3 : (∑ e ∈ (G.edgeFinset.filter (fun e => v ∈ e)) \ {e1, e2}, kknThirdWeight G M1 M2 e) = 3 / 7 := by
        have h_each : ∀ e ∈ (G.edgeFinset.filter (fun e => v ∈ e)) \ {e1, e2}, kknThirdWeight G M1 M2 e = 3 / 7 := by
          intro e he
          simp only [mem_sdiff, mem_filter, mem_insert, mem_singleton, not_or] at he
          have he_not1 : e ∉ M1.val := by
            intro h; have : e ∈ M1.val.filter (fun e => v ∈ e) := mem_filter.mpr ⟨h, he.1.2⟩
            rw [he1, mem_singleton] at this; exact he.2.1 this
          have he_not2 : e ∉ M2.val := by
            intro h; have : e ∈ M2.val.filter (fun e => v ∈ e) := mem_filter.mpr ⟨h, he.1.2⟩
            rw [he2, mem_singleton] at this; exact he.2.2 this
          have he_not12 : ¬(e ∈ M1.val ∧ e ∈ M2.val) := fun h => he_not1 h.1
          have he_notU : ¬(e ∈ M1.val ∨ e ∈ M2.val) := by
            intro h; rcases h with h1 | h2; exact he_not1 h1; exact he_not2 h2
          dsimp [kknThirdWeight]
          simp only [ite_eq_right he_not12, ite_eq_right he_notU, ite_eq_left he.1.1]
        rw [Finset.sum_congr rfl h_each, Finset.sum_const, nsmul_eq_mul]
        have h_diff_card : ((G.edgeFinset.filter (fun e => v ∈ e)) \ {e1, e2}).card = 1 := by
          have h_sub : ({e1, e2} : Finset (Sym2 V)) ⊆ G.edgeFinset.filter (fun e => v ∈ e) := by
            simp only [insert_subset_iff, singleton_subset_iff, mem_filter]
            exact ⟨⟨M1.property.1 he1_in.1, he1_in.2⟩, ⟨M2.property.1 he2_in.1, he2_in.2⟩⟩
          have h2 := Finset.card_sdiff_add_card_eq_card h_sub
          have hs2 : ({e1, e2} : Finset (Sym2 V)).card = 2 := Finset.card_pair he12_eq
          omega
        rw [h_diff_card]
        norm_num
      have : ({e1, e2} : Finset (Sym2 V)) = {e1} ∪ {e2} := rfl
      simp only [Finset.sum_singleton, h1, h2]
      rw [← this, h3]
      norm_num
  · -- Odd cuts: weight >= 1
    intro X hX
    rw [kknThirdWeight_boundary_eval]
    have hk_odd := odd_boundary_of_odd G hC X hX
    have ha_odd := odd_crossingCard_of_odd G M1 X hX
    have hb_odd := odd_crossingCard_of_odd G M2 X hX
    have ha_le : crossingCard G M1.val X ≤ (SimpleGraph.edgeBoundary G X).card := card_le_card inter_subset_right
    have hb_le : crossingCard G M2.val X ≤ (SimpleGraph.edgeBoundary G X).card := card_le_card inter_subset_right
    have hk_ge3 : 3 ≤ (SimpleGraph.edgeBoundary G X).card := hOdd X hX
    by_cases hk3 : (SimpleGraph.edgeBoundary G X).card = 3
    · have ha1 := hM1_3 X hX hk3
      have hb1 := hM2_3 X hX hk3
      rw [hk3, ha1, hb1]
      norm_num
    · by_cases hk5 : (SimpleGraph.edgeBoundary G X).card = 5
      · by_cases ha5 : crossingCard G M1.val X = 5
        · have h_eq : SimpleGraph.edgeBoundary G X = M1.val ∩ SimpleGraph.edgeBoundary G X :=
            (Finset.eq_of_subset_of_card_le inter_subset_right (by dsimp [crossingCard] at ha5; rw [hk5, ha5])).symm
          have h_sub : SimpleGraph.edgeBoundary G X ⊆ M1.val := by rw [h_eq]; exact inter_subset_left
          have hb1 := hM2_5 X hX hk5 h_sub
          rw [hk5, ha5, hb1]
          norm_num
        · have ha_le3 : crossingCard G M1.val X ≤ 3 := by
            have : Odd (crossingCard G M1.val X) := ha_odd
            have h_mod := Nat.odd_iff.mp this
            omega
          have hb_le5 : crossingCard G M2.val X ≤ 5 := by
            omega
          have ha_cast : (crossingCard G M1.val X : ℚ) ≤ 3 := by exact_mod_cast ha_le3
          have hb_cast : (crossingCard G M2.val X : ℚ) ≤ 5 := by exact_mod_cast hb_le5
          have hk_cast : ((SimpleGraph.edgeBoundary G X).card : ℚ) = 5 := by exact_mod_cast hk5
          rw [hk_cast]
          linarith
      · have hk7 : (SimpleGraph.edgeBoundary G X).card ≥ 7 := by
          have : Odd (SimpleGraph.edgeBoundary G X).card := hk_odd
          have h_mod := Nat.odd_iff.mp this
          omega
        have hk_cast : ((SimpleGraph.edgeBoundary G X).card : ℚ) ≥ 7 := by exact_mod_cast hk7
        have ha_cast : (crossingCard G M1.val X : ℚ) ≤ ((SimpleGraph.edgeBoundary G X).card : ℚ) := by exact_mod_cast ha_le
        have hb_cast : (crossingCard G M2.val X : ℚ) ≤ ((SimpleGraph.edgeBoundary G X).card : ℚ) := by exact_mod_cast hb_le
        linarith

/-- Shared rounding step for the 7/9 routes: whenever the KKN third vector is
feasible for `(M1, M2)`, some third perfect matching covers the union plus a
`3/7` share of the edges missed by the pair. -/
theorem kkn_third_matching_coverage (G : SimpleGraph V) [DecidableRel G.Adj]
    (hC : IsCubic G) (hOdd : OddBoundaryGeThree G)
    (M1 M2 : Cubic.Matching.PerfectMatchingEdges G)
    (hM1_3 : ∀ X : Finset V, Odd X.card → (SimpleGraph.edgeBoundary G X).card = 3 → crossingCard G M1.val X = 1)
    (hM2_3 : ∀ X : Finset V, Odd X.card → (SimpleGraph.edgeBoundary G X).card = 3 → crossingCard G M2.val X = 1)
    (hM2_5 : ∀ X : Finset V, Odd X.card → (SimpleGraph.edgeBoundary G X).card = 5 → SimpleGraph.edgeBoundary G X ⊆ M1.val → crossingCard G M2.val X = 1) :
    ∃ M3 : Cubic.Matching.PerfectMatchingEdges G,
      7 * covered3Card G M1 M2 M3 ≥
        4 * matchingUnionCard G M1 M2 + 3 * G.edgeFinset.card := by
  classical
  have hw3 := kknThirdWeight_is_fractional G hC hOdd M1 M2 hM1_3 hM2_3 hM2_5
  let c : Sym2 V → ℚ := fun e => if e ∈ G.edgeFinset \ (M1.val ∪ M2.val) then 1 else 0
  obtain ⟨M3, h_obj, _⟩ := edmonds_weighted_rounding G (kknThirdWeight G M1 M2) hw3 c
  refine ⟨M3, ?_⟩
  have h_obj_M3 : objective c G M3 = ((M3.val \ (M1.val ∪ M2.val)).card : ℚ) := by
    dsimp [objective, c]
    have h_eq : (∑ e ∈ M3.val, if e ∈ G.edgeFinset \ (M1.val ∪ M2.val) then (1 : ℚ) else 0) =
        ∑ e ∈ M3.val \ (M1.val ∪ M2.val), (1 : ℚ) := by
      rw [← Finset.sum_filter]
      apply Finset.sum_congr
      · ext e; simp only [mem_filter, mem_sdiff]; constructor
        · rintro ⟨heM3, _, heU⟩; exact ⟨heM3, heU⟩
        · rintro ⟨heM3, heU⟩; exact ⟨heM3, M3.property.1 heM3, heU⟩
      · intros; rfl
    rw [h_eq, Finset.sum_const, nsmul_eq_mul, mul_one]
  have h_avg : (∑ e ∈ G.edgeFinset, c e * kknThirdWeight G M1 M2 e) =
      ((G.edgeFinset.card - matchingUnionCard G M1 M2 : ℕ) : ℚ) * (3 / 7) := by
    dsimp [c, kknThirdWeight, matchingUnionCard]
    have h_term : ∀ e ∈ G.edgeFinset,
        (if e ∈ G.edgeFinset \ (M1.val ∪ M2.val) then (1 : ℚ) else 0) *
        (if e ∈ M1.val ∧ e ∈ M2.val then 1 / 7 else if e ∈ M1.val ∨ e ∈ M2.val then 2 / 7 else if e ∈ G.edgeFinset then 3 / 7 else 0) =
        (if e ∈ G.edgeFinset \ (M1.val ∪ M2.val) then (3 / 7 : ℚ) else 0) := by
      intro e he
      by_cases heU : e ∈ M1.val ∪ M2.val
      · have h_not : e ∉ G.edgeFinset \ (M1.val ∪ M2.val) := fun h => (mem_sdiff.mp h).2 heU
        simp only [ite_eq_right h_not, zero_mul]
      · have h_in : e ∈ G.edgeFinset \ (M1.val ∪ M2.val) := mem_sdiff.mpr ⟨he, heU⟩
        have heM1 : e ∉ M1.val := fun h => heU (mem_union_left M2.val h)
        have heM2 : e ∉ M2.val := fun h => heU (mem_union_right M1.val h)
        have he12 : ¬(e ∈ M1.val ∧ e ∈ M2.val) := fun h => heM1 h.1
        have hU_or : ¬(e ∈ M1.val ∨ e ∈ M2.val) := by
          intro h; rcases h with h1 | h2; exact heM1 h1; exact heM2 h2
        simp only [ite_eq_left h_in, ite_eq_right he12, ite_eq_right hU_or, ite_eq_left he, one_mul]
    have h_sum_rew : (∑ e ∈ G.edgeFinset,
        (if e ∈ G.edgeFinset \ (M1.val ∪ M2.val) then (1 : ℚ) else 0) *
        (if e ∈ M1.val ∧ e ∈ M2.val then 1 / 7 else if e ∈ M1.val ∨ e ∈ M2.val then 2 / 7 else if e ∈ G.edgeFinset then 3 / 7 else 0)) =
        ∑ e ∈ G.edgeFinset, (if e ∈ G.edgeFinset \ (M1.val ∪ M2.val) then (3 / 7 : ℚ) else 0) :=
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
  rw [h_sub_cast] at h_obj
  have h_seven_q : 7 * (covered3Card G M1 M2 M3 : ℚ) ≥
      4 * (matchingUnionCard G M1 M2 : ℚ) + 3 * (G.edgeFinset.card : ℚ) := by
    rw [h_cov_cast]
    linarith [h_obj]
  exact_mod_cast h_seven_q

/-- Priority 2 headline theorem: The original Kaiser--Kral--Norine bound m3 >= 27/35. -/
theorem kkn_twenty_seven_thirty_fifths (G : SimpleGraph V) [DecidableRel G.Adj]
    (hC : IsCubic G) (hOdd : OddBoundaryGeThree G) :
    ∃ M1 M2 M3 : Cubic.Matching.PerfectMatchingEdges G,
      35 * covered3Card G M1 M2 M3 ≥ 27 * G.edgeFinset.card := by
  classical
  obtain ⟨M1, M2, h_KKN, hM1_3, hM2_3, hM2_5⟩ := kkn_pair G hC hOdd
  obtain ⟨M3, h_seven⟩ :=
    kkn_third_matching_coverage G hC hOdd M1 M2 hM1_3 hM2_3 hM2_5
  exact ⟨M1, M2, M3, kkn_three_arithmetic (matchingUnionCard G M1 M2) G.edgeFinset.card
    (covered3Card G M1 M2 M3) h_KKN h_seven⟩

/-- `prop:overlaptwelve`: the two-matching gateway to 7/9.  The cut conditions
are exactly those making the KKN third vector feasible, and the overlap bound
`12 * |M1 ∩ M2| <= |V|` upgrades the resulting coverage to `7/9`. -/
theorem two_matching_gateway_seven_ninths (G : SimpleGraph V) [DecidableRel G.Adj]
    (hC : IsCubic G) (hOdd : OddBoundaryGeThree G)
    (M1 M2 : Cubic.Matching.PerfectMatchingEdges G)
    (hM1_3 : ∀ X : Finset V, Odd X.card → (SimpleGraph.edgeBoundary G X).card = 3 → crossingCard G M1.val X = 1)
    (hM2_3 : ∀ X : Finset V, Odd X.card → (SimpleGraph.edgeBoundary G X).card = 3 → crossingCard G M2.val X = 1)
    (hM2_5 : ∀ X : Finset V, Odd X.card → (SimpleGraph.edgeBoundary G X).card = 5 → SimpleGraph.edgeBoundary G X ⊆ M1.val → crossingCard G M2.val X = 1)
    (h_overlap : 12 * matchingInterCard G M1 M2 ≤ Fintype.card V) :
    ∃ M3 : Cubic.Matching.PerfectMatchingEdges G,
      9 * covered3Card G M1 M2 M3 ≥ 7 * G.edgeFinset.card := by
  obtain ⟨M3, h_seven⟩ :=
    kkn_third_matching_coverage G hC hOdd M1 M2 hM1_3 hM2_3 hM2_5
  refine ⟨M3, ?_⟩
  have h_edge := cubic_edge_count G hC
  have h_sum := union_inter_card G M1 M2
  exact two_matching_gateway_arithmetic (Fintype.card V) G.edgeFinset.card
    (matchingUnionCard G M1 M2) (matchingInterCard G M1 M2) (covered3Card G M1 M2 M3)
    h_edge h_sum h_overlap h_seven

/-- Priority 2 wrapper: Standard bridgeless cubic graphs satisfy 35 * covered3Card >= 27 * edgeCount. -/
theorem kkn_twenty_seven_thirty_fifths_bridgeless (G : SimpleGraph V) [DecidableRel G.Adj]
    (hC : IsCubic G) (hB : SimpleGraph.HasNoBridge G) :
    ∃ M1 M2 M3 : Cubic.Matching.PerfectMatchingEdges G,
      35 * covered3Card G M1 M2 M3 ≥ 27 * G.edgeFinset.card := by
  have hOdd := oddBoundaryGeThree_of_hasNoBridge G hC hB
  exact kkn_twenty_seven_thirty_fifths G hC hOdd

end SnarkBounds
