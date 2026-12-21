module

public import Mathlib.Data.Rat.Lemmas
public import Mathlib.Algebra.Order.Field.Rat
public import Mathlib.Data.Finset.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Tauto
public import SnarkBounds.Basic
public import SnarkBounds.Boundary
public import SnarkBounds.FractionalMatching
public import SnarkBounds.EdmondsAxiom
public import SnarkBounds.Arithmetic
public import SnarkBounds.KKNPair
public import SnarkBounds.NoCyclicFive
public import SnarkBounds.CyclePacking
public import SnarkBounds.StructuralBoundary
public import SnarkBounds.ForestShore
public import SnarkBounds.CycleCertificate
public import Cubic.Matching.External.Edmonds
public import Cubic.Basic

@[expose] public section


open Finset SimpleGraph

namespace SnarkBounds

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The parameterized odd cyclic-cut boundary condition for level r >= 2:
    every odd edge boundary of size 5, 7, ..., 2r - 1 is crossed at most k - 2 times
    by any perfect matching. -/
def HierarchyBoundaryCondition (G : SimpleGraph V) [DecidableRel G.Adj] (r : ℕ) : Prop :=
  ∀ M : Cubic.Matching.PerfectMatchingEdges G, ∀ X : Finset V,
    Odd X.card → (SimpleGraph.edgeBoundary G X).card ≤ 2 * r - 1 → (SimpleGraph.edgeBoundary G X).card ≥ 5 →
      crossingCard G M.val X ≤ (SimpleGraph.edgeBoundary G X).card - 2

/-- At level r = 2, the hierarchy condition holds vacuously for all cubic graphs. -/
lemma hierarchy_r2_holds (G : SimpleGraph V) [DecidableRel G.Adj] :
    HierarchyBoundaryCondition G 2 := by
  intro M X hX h_le h_ge
  omega

/-- At level r = 3, the hierarchy condition is logically equivalent to FiveBoundaryMatchingBound. -/
lemma hierarchy_r3_iff_fiveBoundary (G : SimpleGraph V) [DecidableRel G.Adj] (hC : IsCubic G) :
    HierarchyBoundaryCondition G 3 ↔ FiveBoundaryMatchingBound G := by
  constructor
  · intro hH M X hX h5
    have h_le : (SimpleGraph.edgeBoundary G X).card ≤ 2 * 3 - 1 := by omega
    have h_ge : (SimpleGraph.edgeBoundary G X).card ≥ 5 := by omega
    have := hH M X hX h_le h_ge
    omega
  · intro hFive M X hX h_le h_ge
    have h5 : (SimpleGraph.edgeBoundary G X).card = 5 := by
      have hk_odd := odd_boundary_of_odd G hC X hX
      have h_mod := Nat.odd_iff.mp hk_odd
      omega
    have := hFive M X hX h5
    omega

/-- The cyclic odd-cut hypothesis supplies the forest-shore bound required by
    the level-r hierarchy. -/
theorem hierarchyBoundaryCondition_of_cyclicOddCutAtLeast
    (G : SimpleGraph V) [DecidableRel G.Adj] (r : ℕ) (_hr : 2 ≤ r)
    (hC : IsCubic G) (hCyc : CyclicOddCutAtLeast G r) :
    HierarchyBoundaryCondition G r := by
  intro M X hX hk_le hk_ge
  have hk_odd := odd_boundary_of_odd G hC X hX
  have hk_ne3 : (SimpleGraph.edgeBoundary G X).card ≠ 3 := by omega
  have h_not_cyclic : ¬ IsCyclicBoundary G X := by
    intro h_cyclic
    have hk_large := hCyc X hX h_cyclic hk_ne3
    omega
  have h_shore : ShoreIsAcyclic G X ∨
      ShoreIsAcyclic G (Finset.univ \ X) := by
    by_cases h_acyclic : ShoreIsAcyclic G X
    · exact Or.inl h_acyclic
    · right
      by_contra h_compl
      exact h_not_cyclic ⟨h_acyclic, h_compl⟩
  have h_cross_le : crossingCard G M.val X ≤ (SimpleGraph.edgeBoundary G X).card :=
    card_le_card inter_subset_right
  by_contra h_bound
  have h_cross_odd := odd_crossingCard_of_odd G M X hX
  have h_full : crossingCard G M.val X = (SimpleGraph.edgeBoundary G X).card := by
    have hk_mod := Nat.odd_iff.mp hk_odd
    have h_cross_mod := Nat.odd_iff.mp h_cross_odd
    omega
  rcases h_shore with h_acyclic | h_acyclic
  · have hX_pos : 0 < X.card := by
      rcases hX with ⟨k, hk⟩
      omega
    have h_sparse := internalEdges_lt_card_of_acyclic_of_pos G X hX_pos h_acyclic
    have h_dense := internal_edges_ge_card_of_crossing_full G hC M X
      (SimpleGraph.edgeBoundary G X).card rfl h_full
    omega
  · have h_compl_pos : 0 < (Finset.univ \ X).card := by
      by_contra h_zero
      have h_empty : Finset.univ \ X = ∅ := Finset.card_eq_zero.mp (by omega)
      have h_boundary_zero : (SimpleGraph.edgeBoundary G (Finset.univ \ X)).card = 0 := by
        simp [h_empty, SimpleGraph.edgeBoundary]
      rw [boundary_compl G X] at h_boundary_zero
      omega
    have h_boundary_compl : SimpleGraph.edgeBoundary G (Finset.univ \ X) = SimpleGraph.edgeBoundary G X :=
      boundary_compl G X
    have h_full_compl : crossingCard G M.val (Finset.univ \ X) =
        (SimpleGraph.edgeBoundary G (Finset.univ \ X)).card := by
      dsimp [crossingCard]
      rw [h_boundary_compl]
      exact h_full
    have h_sparse := internalEdges_lt_card_of_acyclic_of_pos G
      (Finset.univ \ X) h_compl_pos h_acyclic
    have h_dense := internal_edges_ge_card_of_crossing_full G hC M
      (Finset.univ \ X) (SimpleGraph.edgeBoundary G (Finset.univ \ X)).card rfl h_full_compl
    omega

/-- The parameterized Edmonds weight vector z2 for level r. -/
def hierarchyZ2 (G : SimpleGraph V) [DecidableRel G.Adj] (r : ℕ)
    (M1 : Cubic.Matching.PerfectMatchingEdges G) (e : Sym2 V) : ℚ :=
  if e ∈ M1.val then 1 / (2 * (r : ℚ) + 1)
  else if e ∈ G.edgeFinset then (r : ℚ) / (2 * (r : ℚ) + 1)
  else 0

/-- Algebraic evaluation of hierarchyZ2 on an edge boundary. -/
lemma hierarchyZ2_boundary_eval (G : SimpleGraph V) [DecidableRel G.Adj]
    (r : ℕ) (M1 : Cubic.Matching.PerfectMatchingEdges G) (X : Finset V) :
    (∑ e ∈ (SimpleGraph.edgeBoundary G X), (hierarchyZ2 G r M1) e) =
      ((crossingCard G M1.val X : ℚ) + (r : ℚ) * (((SimpleGraph.edgeBoundary G X).card : ℚ) - (crossingCard G M1.val X : ℚ))) / (2 * (r : ℚ) + 1) := by
  classical
  let S := SimpleGraph.edgeBoundary G X
  let SM1 := S ∩ M1.val
  let SM0 := S \ M1.val
  have h_part : S = SM1 ∪ SM0 := by
    ext e; simp only [S, SM1, SM0, mem_union, mem_inter, mem_sdiff]; tauto
  have hd : Disjoint SM1 SM0 := by
    rw [Finset.disjoint_left]; intro e h1 h2
    have he1 : e ∈ M1.val := (mem_inter.mp h1).2
    have he2 : e ∉ M1.val := (mem_sdiff.mp h2).2
    exact he2 he1
  have h_sum_split : ∑ e ∈ S, hierarchyZ2 G r M1 e =
      (∑ e ∈ SM1, (1 / (2 * (r : ℚ) + 1))) + (∑ e ∈ SM0, ((r : ℚ) / (2 * (r : ℚ) + 1))) := by
    rw [h_part, Finset.sum_union hd]
    congr 1
    · apply Finset.sum_congr rfl; intro e he
      have heM1 : e ∈ M1.val := (mem_inter.mp he).2
      simp only [hierarchyZ2, ite_eq_left heM1]
    · apply Finset.sum_congr rfl; intro e he
      have heG : e ∈ G.edgeFinset := (mem_filter.mp (mem_sdiff.mp he).1).1
      have heM1 : e ∉ M1.val := (mem_sdiff.mp he).2
      simp only [hierarchyZ2, ite_eq_right heM1, ite_eq_left heG]
  have h_rew : (∑ e ∈ SimpleGraph.edgeBoundary G X, hierarchyZ2 G r M1 e) = ∑ e ∈ S, hierarchyZ2 G r M1 e := rfl
  rw [h_rew, h_sum_split, Finset.sum_const, Finset.sum_const, nsmul_eq_mul, nsmul_eq_mul]
  have h_a : SM1.card = crossingCard G M1.val X := by
    dsimp [SM1, S, crossingCard]; rw [inter_comm]
  have h_k : SM0.card = (SimpleGraph.edgeBoundary G X).card - crossingCard G M1.val X := by
    dsimp [SM0, S]
    have h_inter_sub : SimpleGraph.edgeBoundary G X ∩ M1.val ⊆ SimpleGraph.edgeBoundary G X := inter_subset_left
    have h_sdiff_eq : SimpleGraph.edgeBoundary G X \ M1.val = SimpleGraph.edgeBoundary G X \ (SimpleGraph.edgeBoundary G X ∩ M1.val) := by
      ext e; simp only [mem_sdiff, mem_inter]; tauto
    rw [h_sdiff_eq, Finset.card_sdiff, inter_eq_left.mpr h_inter_sub]
    have : (SimpleGraph.edgeBoundary G X ∩ M1.val).card = crossingCard G M1.val X := by
      dsimp [crossingCard]; rw [inter_comm]
    rw [this]
  have h_le : crossingCard G M1.val X ≤ (SimpleGraph.edgeBoundary G X).card := by
    dsimp [crossingCard]; rw [inter_comm]; exact card_le_card inter_subset_left
  have h_diff_cast : (SM0.card : ℚ) = ((SimpleGraph.edgeBoundary G X).card : ℚ) - (crossingCard G M1.val X : ℚ) := by
    rw [h_k, Nat.cast_sub h_le]
  rw [h_a, h_diff_cast]
  ring

/-- hierarchyZ2 is a fractional perfect matching. -/
lemma hierarchyZ2_is_fractional (G : SimpleGraph V) [DecidableRel G.Adj]
    (r : ℕ) (hr : r ≥ 2) (hC : IsCubic G) (hOdd : OddBoundaryGeThree G)
    (hH : HierarchyBoundaryCondition G r) (M1 : Cubic.Matching.PerfectMatchingEdges G)
    (hM1_3 : ∀ X : Finset V, Odd X.card → (SimpleGraph.edgeBoundary G X).card = 3 → crossingCard G M1.val X = 1) :
    Cubic.Matching.IsFractionalPerfectMatching G (hierarchyZ2 G r M1) := by
  classical
  have hr_q : (r : ℚ) ≥ 2 := by exact_mod_cast hr
  have h_denom : 2 * (r : ℚ) + 1 > 0 := by linarith
  refine ⟨?_, ?_, ?_, ?_⟩
  · -- Bounds on edges: 0 <= w(e) <= 1
    intro e he
    dsimp [hierarchyZ2]
    by_cases he1 : e ∈ M1.val
    · simp only [ite_eq_left he1]
      constructor
      · positivity
      · rw [div_le_iff₀ h_denom]; linarith
    · simp only [ite_eq_right he1, ite_eq_left he]
      constructor
      · positivity
      · rw [div_le_iff₀ h_denom]; linarith
  · -- Outside G.edgeFinset: w(e) = 0
    intro e he
    dsimp [hierarchyZ2]
    have he1 : e ∉ M1.val := fun h => he (M1.property.1 h)
    simp only [ite_eq_right he1, ite_eq_right he]
  · -- Vertex incidence sum = 1
    intro v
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
    dsimp [SimpleGraph.incident]
    rw [h_inc_split, Finset.sum_union hd]
    have h1 : hierarchyZ2 G r M1 e1 = 1 / (2 * (r : ℚ) + 1) := by
      dsimp [hierarchyZ2]; simp only [ite_eq_left he1_in.1]
    have h2 : (∑ e ∈ (G.edgeFinset.filter (fun e => v ∈ e)) \ {e1}, hierarchyZ2 G r M1 e) =
        2 * ((r : ℚ) / (2 * (r : ℚ) + 1)) := by
      have h_each : ∀ e ∈ (G.edgeFinset.filter (fun e => v ∈ e)) \ {e1}, hierarchyZ2 G r M1 e = (r : ℚ) / (2 * (r : ℚ) + 1) := by
        intro e he
        simp only [mem_sdiff, mem_filter, mem_singleton] at he
        have he_not1 : e ∉ M1.val := by
          intro h; have : e ∈ M1.val.filter (fun e => v ∈ e) := mem_filter.mpr ⟨h, he.1.2⟩
          rw [he1, mem_singleton] at this; exact he.2 this
        dsimp [hierarchyZ2]
        simp only [ite_eq_right he_not1, ite_eq_left he.1.1]
      rw [Finset.sum_congr rfl h_each, Finset.sum_const, nsmul_eq_mul]
      have h_diff_card : ((G.edgeFinset.filter (fun e => v ∈ e)) \ {e1}).card = 2 := by
        have h_sub : ({e1} : Finset (Sym2 V)) ⊆ G.edgeFinset.filter (fun e => v ∈ e) := by
          simp only [singleton_subset_iff, mem_filter]; exact ⟨M1.property.1 he1_in.1, he1_in.2⟩
        have h_deg3 : (G.edgeFinset.filter (fun e => v ∈ e)).card = 3 := hC v
        rw [Finset.card_sdiff, inter_eq_left.mpr h_sub, h_deg3, card_singleton]
      rw [h_diff_card]
      push_cast; rfl
    simp only [Finset.sum_singleton, h1, h2]
    have : 2 * (r : ℚ) + 1 ≠ 0 := by linarith
    field_simp; ring
  · -- Odd cuts: weight >= 1
    intro X hX
    rw [hierarchyZ2_boundary_eval]
    have hk_odd := odd_boundary_of_odd G hC X hX
    have ha_odd := odd_crossingCard_of_odd G M1 X hX
    have ha_le : crossingCard G M1.val X ≤ (SimpleGraph.edgeBoundary G X).card := by
      dsimp [crossingCard]; rw [inter_comm]; exact card_le_card inter_subset_left
    have hk_ge3 : 3 ≤ (SimpleGraph.edgeBoundary G X).card := hOdd X hX
    by_cases hk3 : (SimpleGraph.edgeBoundary G X).card = 3
    · have ha1 := hM1_3 X hX hk3
      have ha_cast : (crossingCard G M1.val X : ℚ) = 1 := by exact_mod_cast ha1
      have hk_cast : ((SimpleGraph.edgeBoundary G X).card : ℚ) = 3 := by exact_mod_cast hk3
      rw [ha_cast, hk_cast]
      rw [le_div_iff₀ h_denom]
      linarith
    · by_cases hk_le : (SimpleGraph.edgeBoundary G X).card ≤ 2 * r - 1
      · have hk_ge5 : (SimpleGraph.edgeBoundary G X).card ≥ 5 := by
          have : Odd (SimpleGraph.edgeBoundary G X).card := hk_odd
          have h_mod := Nat.odd_iff.mp this
          omega
        have ha_le_k2 := hH M1 X hX hk_le hk_ge5
        have ha_cast : (crossingCard G M1.val X : ℚ) ≤ ((SimpleGraph.edgeBoundary G X).card : ℚ) - 2 := by
          have h_sub_le : 2 ≤ (SimpleGraph.edgeBoundary G X).card := by omega
          have h_cast_sub : (((SimpleGraph.edgeBoundary G X).card - 2 : ℕ) : ℚ) = ((SimpleGraph.edgeBoundary G X).card : ℚ) - 2 := by
            push_cast [Nat.cast_sub h_sub_le]; rfl
          have : (crossingCard G M1.val X : ℚ) ≤ (((SimpleGraph.edgeBoundary G X).card - 2 : ℕ) : ℚ) := by exact_mod_cast ha_le_k2
          rw [h_cast_sub] at this
          exact this
        have hk5_cast : ((SimpleGraph.edgeBoundary G X).card : ℚ) ≥ 5 := by exact_mod_cast hk_ge5
        rw [le_div_iff₀ h_denom]
        have h_alg : ((crossingCard G M1.val X : ℚ) + (r : ℚ) * (((SimpleGraph.edgeBoundary G X).card : ℚ) - (crossingCard G M1.val X : ℚ))) =
            (1 - (r : ℚ)) * (crossingCard G M1.val X : ℚ) + (r : ℚ) * ((SimpleGraph.edgeBoundary G X).card : ℚ) := by ring
        rw [h_alg]
        have h_step : (1 - (r : ℚ)) * (crossingCard G M1.val X : ℚ) ≥
            (1 - (r : ℚ)) * (((SimpleGraph.edgeBoundary G X).card : ℚ) - 2) := by
          nlinarith [ha_cast, hr_q]
        linarith [h_step, hk5_cast, hr_q]
      · have hk_ge_2r1 : (SimpleGraph.edgeBoundary G X).card ≥ 2 * r + 1 := by
          have : Odd (SimpleGraph.edgeBoundary G X).card := hk_odd
          have h_mod := Nat.odd_iff.mp this
          omega
        have hk_cast : ((SimpleGraph.edgeBoundary G X).card : ℚ) ≥ 2 * (r : ℚ) + 1 := by exact_mod_cast hk_ge_2r1
        have ha_cast : (crossingCard G M1.val X : ℚ) ≤ ((SimpleGraph.edgeBoundary G X).card : ℚ) := by exact_mod_cast ha_le
        rw [le_div_iff₀ h_denom]
        have h_alg : ((crossingCard G M1.val X : ℚ) + (r : ℚ) * (((SimpleGraph.edgeBoundary G X).card : ℚ) - (crossingCard G M1.val X : ℚ))) =
            (1 - (r : ℚ)) * (crossingCard G M1.val X : ℚ) + (r : ℚ) * ((SimpleGraph.edgeBoundary G X).card : ℚ) := by ring
        rw [h_alg]
        have h_step : (1 - (r : ℚ)) * (crossingCard G M1.val X : ℚ) ≥
            (1 - (r : ℚ)) * ((SimpleGraph.edgeBoundary G X).card : ℚ) := by
          nlinarith [ha_cast, hr_q]
        linarith [h_step, hk_cast, hr_q]

/-- Selection of M2 via Edmonds rounding on hierarchyZ2. -/
lemma hierarchy_two_matchings (G : SimpleGraph V) [DecidableRel G.Adj]
    (r : ℕ) (hr : r ≥ 2) (hC : IsCubic G) (hOdd : OddBoundaryGeThree G)
    (hH : HierarchyBoundaryCondition G r) (M1 : Cubic.Matching.PerfectMatchingEdges G)
    (hM1_3 : ∀ X : Finset V, Odd X.card → (SimpleGraph.edgeBoundary G X).card = 3 → crossingCard G M1.val X = 1) :
    ∃ M2 : Cubic.Matching.PerfectMatchingEdges G,
      3 * (2 * r + 1) * matchingUnionCard G M1 M2 ≥ (4 * r + 1) * G.edgeFinset.card ∧
      (∀ X : Finset V, Odd X.card → (SimpleGraph.edgeBoundary G X).card = 3 → crossingCard G M2.val X = 1) ∧
      (∀ X : Finset V, Odd X.card → (SimpleGraph.edgeBoundary G X).card = 2 * r + 1 → SimpleGraph.edgeBoundary G X ⊆ M1.val →
        crossingCard G M2.val X = 1) := by
  classical
  have hw2 := hierarchyZ2_is_fractional G r hr hC hOdd hH M1 hM1_3
  let c : Sym2 V → ℚ := fun e => if e ∈ G.edgeFinset \ M1.val then 1 else 0
  obtain ⟨M2, h_obj, h_tight⟩ := edmonds_weighted_rounding G (hierarchyZ2 G r M1) hw2 c
  refine ⟨M2, ?_, ?_, ?_⟩
  · -- Union bound: 3*(2r+1)*unionCard >= (4r+1)*edgeCount
    have h_obj_M2 : objective c G M2 = ((M2.val \ M1.val).card : ℚ) := by
      dsimp [objective, c]
      have h_eq : (∑ e ∈ M2.val, if e ∈ G.edgeFinset \ M1.val then (1 : ℚ) else 0) =
          ∑ e ∈ M2.val \ M1.val, (1 : ℚ) := by
        rw [← Finset.sum_filter]
        apply Finset.sum_congr
        · ext e; simp only [mem_filter, mem_sdiff]; constructor
          · rintro ⟨heM2, _, heM1⟩; exact ⟨heM2, heM1⟩
          · rintro ⟨heM2, heM1⟩; exact ⟨heM2, M2.property.1 heM2, heM1⟩
        · intros; rfl
      rw [h_eq, Finset.sum_const, nsmul_eq_mul, mul_one]
    have h_avg : (∑ e ∈ G.edgeFinset, c e * hierarchyZ2 G r M1 e) =
        ((G.edgeFinset.card - M1.val.card : ℕ) : ℚ) * ((r : ℚ) / (2 * (r : ℚ) + 1)) := by
      dsimp [c, hierarchyZ2]
      have h_term : ∀ e ∈ G.edgeFinset,
          (if e ∈ G.edgeFinset \ M1.val then (1 : ℚ) else 0) *
          (if e ∈ M1.val then 1 / (2 * (r : ℚ) + 1) else if e ∈ G.edgeFinset then (r : ℚ) / (2 * (r : ℚ) + 1) else 0) =
          (if e ∈ G.edgeFinset \ M1.val then ((r : ℚ) / (2 * (r : ℚ) + 1)) else 0) := by
        intro e he
        by_cases heM : e ∈ M1.val
        · have h_not : e ∉ G.edgeFinset \ M1.val := fun h => (mem_sdiff.mp h).2 heM
          simp only [ite_eq_right h_not, zero_mul]
        · have h_in : e ∈ G.edgeFinset \ M1.val := mem_sdiff.mpr ⟨he, heM⟩
          simp only [ite_eq_left h_in, ite_eq_right heM, ite_eq_left he, one_mul]
      have h_sum_rew : (∑ e ∈ G.edgeFinset,
          (if e ∈ G.edgeFinset \ M1.val then (1 : ℚ) else 0) *
          (if e ∈ M1.val then 1 / (2 * (r : ℚ) + 1) else if e ∈ G.edgeFinset then (r : ℚ) / (2 * (r : ℚ) + 1) else 0)) =
          ∑ e ∈ G.edgeFinset, (if e ∈ G.edgeFinset \ M1.val then ((r : ℚ) / (2 * (r : ℚ) + 1)) else 0) :=
        Finset.sum_congr rfl h_term
      rw [h_sum_rew, ← Finset.sum_filter, Finset.filter_mem_eq_inter,
        inter_eq_right.mpr sdiff_subset, Finset.sum_const, nsmul_eq_mul]
      rw [Finset.card_sdiff, inter_eq_left.mpr M1.property.1]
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
    have hr_q : (r : ℚ) ≥ 2 := by exact_mod_cast hr
    have h_denom : 2 * (r : ℚ) + 1 > 0 := by linarith
    have h_q : (2 * (r : ℚ) + 1) * ((M2.val \ M1.val).card : ℚ) ≥ 2 * (r : ℚ) * (M1.val.card : ℚ) := by
      rw [h_sub_nat] at h_obj
      push_cast at h_obj ⊢
      have h_le_ge : 2 * (M1.val.card : ℚ) * ((r : ℚ) / (2 * (r : ℚ) + 1)) ≤ ((M2.val \ M1.val).card : ℚ) := h_obj
      have h_alg : 2 * (M1.val.card : ℚ) * ((r : ℚ) / (2 * (r : ℚ) + 1)) = (2 * (r : ℚ) * (M1.val.card : ℚ)) / (2 * (r : ℚ) + 1) := by ring
      rw [h_alg] at h_le_ge
      rw [div_le_iff₀ h_denom] at h_le_ge
      linarith [h_le_ge]
    have h_union_q : 3 * (2 * (r : ℚ) + 1) * (matchingUnionCard G M1 M2 : ℚ) ≥ (4 * (r : ℚ) + 1) * (G.edgeFinset.card : ℚ) := by
      push_cast [h_union]
      have h_M1_q : 3 * (M1.val.card : ℚ) = (G.edgeFinset.card : ℚ) := by exact_mod_cast h_M1_rel
      have h_lhs : 3 * (2 * (r : ℚ) + 1) * ((M1.val.card : ℚ) + ((M2.val \ M1.val).card : ℚ)) =
          (2 * (r : ℚ) + 1) * (3 * (M1.val.card : ℚ)) + 3 * ((2 * (r : ℚ) + 1) * ((M2.val \ M1.val).card : ℚ)) := by ring
      rw [h_lhs, h_M1_q]
      have h_step : 3 * ((2 * (r : ℚ) + 1) * ((M2.val \ M1.val).card : ℚ)) ≥ 3 * (2 * (r : ℚ) * (M1.val.card : ℚ)) := by linarith [h_q]
      have h_step2 : 3 * (2 * (r : ℚ) * (M1.val.card : ℚ)) = 2 * (r : ℚ) * (3 * (M1.val.card : ℚ)) := by ring
      rw [h_step2, h_M1_q] at h_step
      linarith
    exact_mod_cast h_union_q
  · -- M2 crosses 3-cuts once
    intro X hX h3
    have h_w : (∑ e ∈ (SimpleGraph.edgeBoundary G X), (hierarchyZ2 G r M1) e) = 1 := by
      rw [hierarchyZ2_boundary_eval]
      have ha1 := hM1_3 X hX h3
      have ha_cast : (crossingCard G M1.val X : ℚ) = 1 := by exact_mod_cast ha1
      have hk_cast : ((SimpleGraph.edgeBoundary G X).card : ℚ) = 3 := by exact_mod_cast h3
      rw [ha_cast, hk_cast]
      have h_pos : 2 * (r : ℚ) + 1 > 0 := by linarith [show (r : ℚ) ≥ 2 by exact_mod_cast hr]
      rw [div_eq_iff (by linarith)]
      ring
    exact h_tight X hX h_w
  · -- M2 crosses M1-full (2r+1)-cuts once
    intro X hX h2r1 h_sub
    have h_w : (∑ e ∈ (SimpleGraph.edgeBoundary G X), (hierarchyZ2 G r M1) e) = 1 := by
      dsimp [hierarchyZ2]
      have h_eq : (∑ e ∈ SimpleGraph.edgeBoundary G X,
          (if e ∈ M1.val then 1 / (2 * (r : ℚ) + 1) else if e ∈ G.edgeFinset then (r : ℚ) / (2 * (r : ℚ) + 1) else 0)) =
          ∑ e ∈ SimpleGraph.edgeBoundary G X, (1 / (2 * (r : ℚ) + 1)) := by
        apply Finset.sum_congr rfl
        intro e he
        simp only [ite_eq_left (h_sub he)]
      rw [h_eq, Finset.sum_const, nsmul_eq_mul, h2r1]
      push_cast
      have h_pos : 2 * (r : ℚ) + 1 > 0 := by linarith [show (r : ℚ) ≥ 2 by exact_mod_cast hr]
      exact mul_one_div_cancel (by linarith)
    exact h_tight X hX h_w

/-- The parameterized Edmonds weight vector z3 for level r. -/
def hierarchyZ3 (G : SimpleGraph V) [DecidableRel G.Adj] (r : ℕ)
    (M1 M2 : Cubic.Matching.PerfectMatchingEdges G) (e : Sym2 V) : ℚ :=
  if e ∈ M1.val ∧ e ∈ M2.val then 1 / (2 * (r : ℚ) + 3)
  else if e ∈ M1.val ∨ e ∈ M2.val then ((r : ℚ) + 2) / (2 * (2 * (r : ℚ) + 3))
  else if e ∈ G.edgeFinset then ((r : ℚ) + 1) / (2 * (r : ℚ) + 3)
  else 0

/-- Algebraic evaluation of hierarchyZ3 on an edge boundary. -/
lemma hierarchyZ3_boundary_eval (G : SimpleGraph V) [DecidableRel G.Adj]
    (r : ℕ) (M1 M2 : Cubic.Matching.PerfectMatchingEdges G) (X : Finset V) :
    (∑ e ∈ (SimpleGraph.edgeBoundary G X), (hierarchyZ3 G r M1 M2) e) =
      (2 * ((r : ℚ) + 1) * ((SimpleGraph.edgeBoundary G X).card : ℚ) - (r : ℚ) * ((crossingCard G M1.val X : ℚ) + (crossingCard G M2.val X : ℚ))) /
        (2 * (2 * (r : ℚ) + 3)) := by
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
  have h_sum_split : ∑ e ∈ S, hierarchyZ3 G r M1 M2 e =
      (∑ e ∈ S11, (1 / (2 * (r : ℚ) + 3))) +
      (∑ e ∈ S10, (((r : ℚ) + 2) / (2 * (2 * (r : ℚ) + 3)))) +
      (∑ e ∈ S01, (((r : ℚ) + 2) / (2 * (2 * (r : ℚ) + 3)))) +
      (∑ e ∈ S00, (((r : ℚ) + 1) / (2 * (r : ℚ) + 3))) := by
    nth_rw 1 [h_part]
    rw [Finset.sum_union hd3, Finset.sum_union hd2, Finset.sum_union hd1]
    congr 1
    · congr 1
      · congr 1
        · apply Finset.sum_congr rfl; intro e he
          have h12 : e ∈ M1.val ∧ e ∈ M2.val := mem_inter.mp (mem_inter.mp he).2
          dsimp [hierarchyZ3]; rw [ite_eq_left h12]
        · apply Finset.sum_congr rfl; intro e he
          have heM1 : e ∈ M1.val := (mem_inter.mp (mem_sdiff.mp he).1).2
          have heM2 : e ∉ M2.val := (mem_sdiff.mp he).2
          have h12 : ¬(e ∈ M1.val ∧ e ∈ M2.val) := fun h => heM2 h.2
          dsimp [hierarchyZ3]; rw [ite_eq_right h12, ite_eq_left (Or.inl heM1)]
      · apply Finset.sum_congr rfl; intro e he
        have heM2 : e ∈ M2.val := (mem_inter.mp (mem_sdiff.mp he).1).2
        have heM1 : e ∉ M1.val := (mem_sdiff.mp he).2
        have h12 : ¬(e ∈ M1.val ∧ e ∈ M2.val) := fun h => heM1 h.1
        dsimp [hierarchyZ3]; rw [ite_eq_right h12, ite_eq_left (Or.inr heM2)]
    · apply Finset.sum_congr rfl; intro e he
      have heG : e ∈ G.edgeFinset := (mem_filter.mp (mem_sdiff.mp he).1).1
      have heU : e ∉ M1.val ∪ M2.val := (mem_sdiff.mp he).2
      rw [mem_union, not_or] at heU
      have h12 : ¬(e ∈ M1.val ∧ e ∈ M2.val) := fun h => heU.1 h.1
      have hU_or : ¬(e ∈ M1.val ∨ e ∈ M2.val) := by
        intro h; rcases h with h1 | h2; exact heU.1 h1; exact heU.2 h2
      dsimp [hierarchyZ3]
      rw [ite_eq_right h12, ite_eq_right hU_or, ite_eq_left heG]
  have h_rew : (∑ e ∈ SimpleGraph.edgeBoundary G X, hierarchyZ3 G r M1 M2 e) = ∑ e ∈ S, hierarchyZ3 G r M1 M2 e := rfl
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
  have : 2 * (r : ℚ) + 3 ≠ 0 := by positivity
  have : 2 * (2 * (r : ℚ) + 3) ≠ 0 := by positivity
  have h1_eq : (1 : ℚ) / (2 * (r : ℚ) + 3) = 2 / (2 * (2 * (r : ℚ) + 3)) := by field_simp
  have h2_eq : ((r : ℚ) + 1) / (2 * (r : ℚ) + 3) = (2 * ((r : ℚ) + 1)) / (2 * (2 * (r : ℚ) + 3)) := by field_simp
  rw [h1_eq, h2_eq]
  have h_t1 : (S11.card : ℚ) * (2 / (2 * (2 * (r : ℚ) + 3))) = ((S11.card : ℚ) * 2) / (2 * (2 * (r : ℚ) + 3)) := by ring
  have h_t2 : (S10.card : ℚ) * (((r : ℚ) + 2) / (2 * (2 * (r : ℚ) + 3))) = ((S10.card : ℚ) * ((r : ℚ) + 2)) / (2 * (2 * (r : ℚ) + 3)) := by ring
  have h_t3 : (S01.card : ℚ) * (((r : ℚ) + 2) / (2 * (2 * (r : ℚ) + 3))) = ((S01.card : ℚ) * ((r : ℚ) + 2)) / (2 * (2 * (r : ℚ) + 3)) := by ring
  have h_t4 : (S00.card : ℚ) * ((2 * ((r : ℚ) + 1)) / (2 * (2 * (r : ℚ) + 3))) = ((S00.card : ℚ) * (2 * ((r : ℚ) + 1))) / (2 * (2 * (r : ℚ) + 3)) := by ring
  rw [h_t1, h_t2, h_t3, h_t4, ← add_div, ← add_div, ← add_div]
  congr 1
  ring

/-- hierarchyZ3 is a fractional perfect matching. -/
lemma hierarchyZ3_is_fractional (G : SimpleGraph V) [DecidableRel G.Adj]
    (r : ℕ) (hr : r ≥ 2) (hC : IsCubic G) (hOdd : OddBoundaryGeThree G)
    (hH : HierarchyBoundaryCondition G r) (M1 M2 : Cubic.Matching.PerfectMatchingEdges G)
    (hM1_3 : ∀ X : Finset V, Odd X.card → (SimpleGraph.edgeBoundary G X).card = 3 → crossingCard G M1.val X = 1)
    (hM2_3 : ∀ X : Finset V, Odd X.card → (SimpleGraph.edgeBoundary G X).card = 3 → crossingCard G M2.val X = 1)
    (hM2_2r1 : ∀ X : Finset V, Odd X.card → (SimpleGraph.edgeBoundary G X).card = 2 * r + 1 → SimpleGraph.edgeBoundary G X ⊆ M1.val →
      crossingCard G M2.val X = 1) :
    Cubic.Matching.IsFractionalPerfectMatching G (hierarchyZ3 G r M1 M2) := by
  classical
  have hr_q : (r : ℚ) ≥ 2 := by exact_mod_cast hr
  have h_denom : 2 * (2 * (r : ℚ) + 3) > 0 := by linarith
  refine ⟨?_, ?_, ?_, ?_⟩
  · -- Bounds on edges: 0 <= w(e) <= 1
    intro e he
    dsimp [hierarchyZ3]
    by_cases he12 : e ∈ M1.val ∧ e ∈ M2.val
    · simp only [ite_eq_left he12]
      constructor
      · positivity
      · have : 2 * (r : ℚ) + 3 > 0 := by linarith
        rw [div_le_iff₀ this]; linarith
    · by_cases heU : e ∈ M1.val ∨ e ∈ M2.val
      · simp only [ite_eq_right he12, ite_eq_left heU]
        constructor
        · positivity
        · rw [div_le_iff₀ h_denom]; linarith
      · simp only [ite_eq_right he12, ite_eq_right heU, ite_eq_left he]
        constructor
        · positivity
        · have : 2 * (r : ℚ) + 3 > 0 := by linarith
          rw [div_le_iff₀ this]; linarith
  · -- Outside G.edgeFinset: w(e) = 0
    intro e he
    dsimp [hierarchyZ3]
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
      have h1 : hierarchyZ3 G r M1 M2 e1 = 1 / (2 * (r : ℚ) + 3) := by
        dsimp [hierarchyZ3]; simp only [ite_eq_left he12_in]
      have h2 : (∑ e ∈ (G.edgeFinset.filter (fun e => v ∈ e)) \ {e1}, hierarchyZ3 G r M1 M2 e) =
          2 * (((r : ℚ) + 1) / (2 * (r : ℚ) + 3)) := by
        have h_each : ∀ e ∈ (G.edgeFinset.filter (fun e => v ∈ e)) \ {e1}, hierarchyZ3 G r M1 M2 e = ((r : ℚ) + 1) / (2 * (r : ℚ) + 3) := by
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
          dsimp [hierarchyZ3]
          simp only [ite_eq_right he_not12, ite_eq_right he_notU, ite_eq_left he.1.1]
        rw [Finset.sum_congr rfl h_each, Finset.sum_const, nsmul_eq_mul]
        have h_diff_card : ((G.edgeFinset.filter (fun e => v ∈ e)) \ {e1}).card = 2 := by
          have h_sub : ({e1} : Finset (Sym2 V)) ⊆ G.edgeFinset.filter (fun e => v ∈ e) := by
            simp only [singleton_subset_iff, mem_filter]; exact ⟨M1.property.1 he1_in.1, he1_in.2⟩
          rw [Finset.card_sdiff, inter_eq_left.mpr h_sub, h_card, card_singleton]
        rw [h_diff_card]
        push_cast; rfl
      simp only [Finset.sum_singleton, h1, h2]
      have : 2 * (r : ℚ) + 3 ≠ 0 := by linarith
      field_simp; ring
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
      have h1 : hierarchyZ3 G r M1 M2 e1 = ((r : ℚ) + 2) / (2 * (2 * (r : ℚ) + 3)) := by
        dsimp [hierarchyZ3]
        simp only [ite_eq_right (fun h : e1 ∈ M1.val ∧ e1 ∈ M2.val => he1_not2 h.2), ite_eq_left (Or.inl he1_in.1)]
      have h2 : hierarchyZ3 G r M1 M2 e2 = ((r : ℚ) + 2) / (2 * (2 * (r : ℚ) + 3)) := by
        dsimp [hierarchyZ3]
        simp only [ite_eq_right (fun h : e2 ∈ M1.val ∧ e2 ∈ M2.val => he2_not1 h.1), ite_eq_left (Or.inr he2_in.1)]
      have h3 : (∑ e ∈ (G.edgeFinset.filter (fun e => v ∈ e)) \ {e1, e2}, hierarchyZ3 G r M1 M2 e) =
          ((r : ℚ) + 1) / (2 * (r : ℚ) + 3) := by
        have h_each : ∀ e ∈ (G.edgeFinset.filter (fun e => v ∈ e)) \ {e1, e2}, hierarchyZ3 G r M1 M2 e = ((r : ℚ) + 1) / (2 * (r : ℚ) + 3) := by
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
          dsimp [hierarchyZ3]
          simp only [ite_eq_right he_not12, ite_eq_right he_notU, ite_eq_left he.1.1]
        rw [Finset.sum_congr rfl h_each, Finset.sum_const, nsmul_eq_mul]
        have h_diff_card : ((G.edgeFinset.filter (fun e => v ∈ e)) \ {e1, e2}).card = 1 := by
          have h_sub : ({e1, e2} : Finset (Sym2 V)) ⊆ G.edgeFinset.filter (fun e => v ∈ e) := by
            simp only [insert_subset_iff, singleton_subset_iff, mem_filter]
            exact ⟨⟨M1.property.1 he1_in.1, he1_in.2⟩, ⟨M2.property.1 he2_in.1, he2_in.2⟩⟩
          rw [Finset.card_sdiff, inter_eq_left.mpr h_sub, h_card, card_pair he12_eq]
        rw [h_diff_card]
        push_cast; ring
      have : ({e1, e2} : Finset (Sym2 V)) = {e1} ∪ {e2} := rfl
      simp only [Finset.sum_singleton, h1, h2]
      rw [← this, h3]
      have : 2 * (r : ℚ) + 3 ≠ 0 := by linarith
      field_simp; ring
  · -- Odd cuts: weight >= 1
    intro X hX
    rw [hierarchyZ3_boundary_eval]
    have hk_odd := odd_boundary_of_odd G hC X hX
    have ha_odd := odd_crossingCard_of_odd G M1 X hX
    have hb_odd := odd_crossingCard_of_odd G M2 X hX
    have ha_le : crossingCard G M1.val X ≤ (SimpleGraph.edgeBoundary G X).card := by
      dsimp [crossingCard]; rw [inter_comm]; exact card_le_card inter_subset_left
    have hb_le : crossingCard G M2.val X ≤ (SimpleGraph.edgeBoundary G X).card := by
      dsimp [crossingCard]; rw [inter_comm]; exact card_le_card inter_subset_left
    have hk_ge3 : 3 ≤ (SimpleGraph.edgeBoundary G X).card := hOdd X hX
    by_cases hk3 : (SimpleGraph.edgeBoundary G X).card = 3
    · have ha1 := hM1_3 X hX hk3
      have hb1 := hM2_3 X hX hk3
      have ha_cast : (crossingCard G M1.val X : ℚ) = 1 := by exact_mod_cast ha1
      have hb_cast : (crossingCard G M2.val X : ℚ) = 1 := by exact_mod_cast hb1
      have hk_cast : ((SimpleGraph.edgeBoundary G X).card : ℚ) = 3 := by exact_mod_cast hk3
      rw [ha_cast, hb_cast, hk_cast]
      rw [le_div_iff₀ h_denom]
      linarith
    · by_cases hk_le : (SimpleGraph.edgeBoundary G X).card ≤ 2 * r - 1
      · have hk_ge5 : (SimpleGraph.edgeBoundary G X).card ≥ 5 := by
          have : Odd (SimpleGraph.edgeBoundary G X).card := hk_odd
          have h_mod := Nat.odd_iff.mp this
          omega
        have ha_le_k2 := hH M1 X hX hk_le hk_ge5
        have hb_le_k2 := hH M2 X hX hk_le hk_ge5
        have ha_cast : (crossingCard G M1.val X : ℚ) ≤ ((SimpleGraph.edgeBoundary G X).card : ℚ) - 2 := by
          have h_sub_le : 2 ≤ (SimpleGraph.edgeBoundary G X).card := by omega
          have h_cast_sub : (((SimpleGraph.edgeBoundary G X).card - 2 : ℕ) : ℚ) = ((SimpleGraph.edgeBoundary G X).card : ℚ) - 2 := by
            push_cast [Nat.cast_sub h_sub_le]; rfl
          have : (crossingCard G M1.val X : ℚ) ≤ (((SimpleGraph.edgeBoundary G X).card - 2 : ℕ) : ℚ) := by exact_mod_cast ha_le_k2
          rw [h_cast_sub] at this
          exact this
        have hb_cast : (crossingCard G M2.val X : ℚ) ≤ ((SimpleGraph.edgeBoundary G X).card : ℚ) - 2 := by
          have h_sub_le : 2 ≤ (SimpleGraph.edgeBoundary G X).card := by omega
          have h_cast_sub : (((SimpleGraph.edgeBoundary G X).card - 2 : ℕ) : ℚ) = ((SimpleGraph.edgeBoundary G X).card : ℚ) - 2 := by
            push_cast [Nat.cast_sub h_sub_le]; rfl
          have : (crossingCard G M2.val X : ℚ) ≤ (((SimpleGraph.edgeBoundary G X).card - 2 : ℕ) : ℚ) := by exact_mod_cast hb_le_k2
          rw [h_cast_sub] at this
          exact this
        have hk5_cast : ((SimpleGraph.edgeBoundary G X).card : ℚ) ≥ 5 := by exact_mod_cast hk_ge5
        rw [le_div_iff₀ h_denom]
        have h_step : 2 * ((r : ℚ) + 1) * ((SimpleGraph.edgeBoundary G X).card : ℚ) - (r : ℚ) * ((crossingCard G M1.val X : ℚ) + (crossingCard G M2.val X : ℚ)) ≥
            2 * ((r : ℚ) + 1) * ((SimpleGraph.edgeBoundary G X).card : ℚ) - (r : ℚ) * (2 * ((SimpleGraph.edgeBoundary G X).card : ℚ) - 4) := by
          nlinarith [ha_cast, hb_cast, hr_q]
        linarith [h_step, hk5_cast, hr_q]
      · by_cases hk_2r1 : (SimpleGraph.edgeBoundary G X).card = 2 * r + 1
        · by_cases ha_full : crossingCard G M1.val X = 2 * r + 1
          · have h_eq : SimpleGraph.edgeBoundary G X = SimpleGraph.edgeBoundary G X ∩ M1.val := by
              apply (Finset.eq_of_subset_of_card_le inter_subset_left ?_).symm
              dsimp [crossingCard] at ha_full
              rw [hk_2r1, inter_comm]
              exact ha_full.symm.le
            have h_sub : SimpleGraph.edgeBoundary G X ⊆ M1.val := by rw [h_eq]; exact inter_subset_right
            have hb1 := hM2_2r1 X hX hk_2r1 h_sub
            have ha_cast : (crossingCard G M1.val X : ℚ) = 2 * (r : ℚ) + 1 := by exact_mod_cast ha_full
            have hb_cast : (crossingCard G M2.val X : ℚ) = 1 := by exact_mod_cast hb1
            have hk_cast : ((SimpleGraph.edgeBoundary G X).card : ℚ) = 2 * (r : ℚ) + 1 := by exact_mod_cast hk_2r1
            rw [ha_cast, hb_cast, hk_cast]
            rw [le_div_iff₀ h_denom]
            nlinarith [hr_q]
          · have ha_le_2r1 : crossingCard G M1.val X ≤ 2 * r - 1 := by
              have : Odd (crossingCard G M1.val X) := ha_odd
              have h_mod := Nat.odd_iff.mp this
              have : crossingCard G M1.val X ≤ 2 * r + 1 := by rw [← hk_2r1]; exact ha_le
              omega
            have hb_le_2r1 : crossingCard G M2.val X ≤ 2 * r + 1 := by rw [← hk_2r1]; exact hb_le
            have ha_cast : (crossingCard G M1.val X : ℚ) ≤ 2 * (r : ℚ) - 1 := by
              have h_sub_le : 1 ≤ 2 * r := by omega
              have h_cast_sub : ((2 * r - 1 : ℕ) : ℚ) = 2 * (r : ℚ) - 1 := by
                push_cast [Nat.cast_sub h_sub_le]; rfl
              have : (crossingCard G M1.val X : ℚ) ≤ ((2 * r - 1 : ℕ) : ℚ) := by exact_mod_cast ha_le_2r1
              rw [h_cast_sub] at this
              exact this
            have hb_cast : (crossingCard G M2.val X : ℚ) ≤ 2 * (r : ℚ) + 1 := by exact_mod_cast hb_le_2r1
            have hk_cast : ((SimpleGraph.edgeBoundary G X).card : ℚ) = 2 * (r : ℚ) + 1 := by exact_mod_cast hk_2r1
            rw [hk_cast]
            rw [le_div_iff₀ h_denom]
            nlinarith [ha_cast, hb_cast, hr_q]
        · have hk_ge_2r3 : (SimpleGraph.edgeBoundary G X).card ≥ 2 * r + 3 := by
            have : Odd (SimpleGraph.edgeBoundary G X).card := hk_odd
            have h_mod := Nat.odd_iff.mp this
            omega
          have hk_cast : ((SimpleGraph.edgeBoundary G X).card : ℚ) ≥ 2 * (r : ℚ) + 3 := by exact_mod_cast hk_ge_2r3
          have ha_cast : (crossingCard G M1.val X : ℚ) ≤ ((SimpleGraph.edgeBoundary G X).card : ℚ) := by exact_mod_cast ha_le
          have hb_cast : (crossingCard G M2.val X : ℚ) ≤ ((SimpleGraph.edgeBoundary G X).card : ℚ) := by exact_mod_cast hb_le
          rw [le_div_iff₀ h_denom]
          have h_step : 2 * ((r : ℚ) + 1) * ((SimpleGraph.edgeBoundary G X).card : ℚ) - (r : ℚ) * ((crossingCard G M1.val X : ℚ) + (crossingCard G M2.val X : ℚ)) ≥
              2 * ((SimpleGraph.edgeBoundary G X).card : ℚ) := by
            nlinarith [ha_cast, hb_cast, hr_q]
          linarith [h_step, hk_cast, hr_q]

/-- Priority 4: Parameterized Edmonds three-matching theorem. -/
theorem hierarchy_three_matchings (G : SimpleGraph V) [DecidableRel G.Adj]
    (r : ℕ) (hr : r ≥ 2) (hC : IsCubic G) (hOdd : OddBoundaryGeThree G)
    (hH : HierarchyBoundaryCondition G r) (M1 : Cubic.Matching.PerfectMatchingEdges G)
    (hM1_3 : ∀ X : Finset V, Odd X.card → (SimpleGraph.edgeBoundary G X).card = 3 → crossingCard G M1.val X = 1) :
    ∃ M2 M3 : Cubic.Matching.PerfectMatchingEdges G,
      3 * (2 * r + 1) * matchingUnionCard G M1 M2 ≥
        (4 * r + 1) * G.edgeFinset.card ∧
      (12 * r ^ 2 + 24 * r + 9) * covered3Card G M1 M2 M3 ≥
        (10 * r ^ 2 + 18 * r + 5) * G.edgeFinset.card := by
  classical
  obtain ⟨M2, h_union_KKN, hM2_3, hM2_2r1⟩ := hierarchy_two_matchings G r hr hC hOdd hH M1 hM1_3
  have hw3 := hierarchyZ3_is_fractional G r hr hC hOdd hH M1 M2 hM1_3 hM2_3 hM2_2r1
  let c : Sym2 V → ℚ := fun e => if e ∈ G.edgeFinset \ (M1.val ∪ M2.val) then 1 else 0
  obtain ⟨M3, h_obj, _⟩ := edmonds_weighted_rounding G (hierarchyZ3 G r M1 M2) hw3 c
  refine ⟨M2, M3, h_union_KKN, ?_⟩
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
  have h_avg : (∑ e ∈ G.edgeFinset, c e * hierarchyZ3 G r M1 M2 e) =
      ((G.edgeFinset.card - matchingUnionCard G M1 M2 : ℕ) : ℚ) * (((r : ℚ) + 1) / (2 * (r : ℚ) + 3)) := by
    dsimp [c, hierarchyZ3, matchingUnionCard]
    have h_term : ∀ e ∈ G.edgeFinset,
        (if e ∈ G.edgeFinset \ (M1.val ∪ M2.val) then (1 : ℚ) else 0) *
        (if e ∈ M1.val ∧ e ∈ M2.val then 1 / (2 * (r : ℚ) + 3) else if e ∈ M1.val ∨ e ∈ M2.val then ((r : ℚ) + 2) / (2 * (2 * (r : ℚ) + 3)) else if e ∈ G.edgeFinset then ((r : ℚ) + 1) / (2 * (r : ℚ) + 3) else 0) =
        (if e ∈ G.edgeFinset \ (M1.val ∪ M2.val) then (((r : ℚ) + 1) / (2 * (r : ℚ) + 3)) else 0) := by
      intro e he
      by_cases heU : e ∈ M1.val ∪ M2.val
      · have h_not : e ∉ G.edgeFinset \ (M1.val ∪ M2.val) := fun h => (mem_sdiff.mp h).2 heU
        simp only [ite_eq_right h_not, zero_mul]
      · have h_in : e ∈ G.edgeFinset \ (M1.val ∪ M2.val) := mem_sdiff.mpr ⟨he, heU⟩
        have heM1 : e ∉ M1.val := fun h => heU (mem_union_left M2.val h)
        have heM2 : e ∉ M2.val := fun h => heU (mem_union_right M1.val h)
        have he12 : ¬(e ∈ M1.val ∧ e ∈ M2.val) := fun h => heM1 h.1
        have heU_or : ¬(e ∈ M1.val ∨ e ∈ M2.val) := by
          intro h; rcases h with h1 | h2; exact heM1 h1; exact heM2 h2
        simp only [ite_eq_left h_in, ite_eq_right he12, ite_eq_right heU_or, ite_eq_left he, one_mul]
    have h_sum_rew : (∑ e ∈ G.edgeFinset,
        (if e ∈ G.edgeFinset \ (M1.val ∪ M2.val) then (1 : ℚ) else 0) *
        (if e ∈ M1.val ∧ e ∈ M2.val then 1 / (2 * (r : ℚ) + 3) else if e ∈ M1.val ∨ e ∈ M2.val then ((r : ℚ) + 2) / (2 * (2 * (r : ℚ) + 3)) else if e ∈ G.edgeFinset then ((r : ℚ) + 1) / (2 * (r : ℚ) + 3) else 0)) =
        ∑ e ∈ G.edgeFinset, (if e ∈ G.edgeFinset \ (M1.val ∪ M2.val) then (((r : ℚ) + 1) / (2 * (r : ℚ) + 3)) else 0) :=
      Finset.sum_congr rfl h_term
    rw [h_sum_rew, ← Finset.sum_filter, Finset.filter_mem_eq_inter,
      inter_eq_right.mpr sdiff_subset, Finset.sum_const, nsmul_eq_mul]
    have h_sub : M1.val ∪ M2.val ⊆ G.edgeFinset := by
      intro e he; simp only [mem_union] at he; rcases he with he1 | he2; exact M1.property.1 he1; exact M2.property.1 he2
    rw [Finset.card_sdiff, inter_eq_left.mpr h_sub]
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
  have hr_q : (r : ℚ) ≥ 2 := by exact_mod_cast hr
  have h_denom : 2 * (r : ℚ) + 3 > 0 := by linarith
  have h_cov_bound_q : (2 * (r : ℚ) + 3) * (covered3Card G M1 M2 M3 : ℚ) ≥
      ((r : ℚ) + 2) * (matchingUnionCard G M1 M2 : ℚ) + ((r : ℚ) + 1) * (G.edgeFinset.card : ℚ) := by
    rw [h_cov_cast]
    have h_alg : ((G.edgeFinset.card : ℚ) - (matchingUnionCard G M1 M2 : ℚ)) * (((r : ℚ) + 1) / (2 * (r : ℚ) + 3)) =
        (((r : ℚ) + 1) * ((G.edgeFinset.card : ℚ) - (matchingUnionCard G M1 M2 : ℚ))) / (2 * (r : ℚ) + 3) := by ring
    rw [h_alg] at h_obj
    have h_le_ge : (((r : ℚ) + 1) * ((G.edgeFinset.card : ℚ) - (matchingUnionCard G M1 M2 : ℚ))) / (2 * (r : ℚ) + 3) ≤
        ((M3.val \ (M1.val ∪ M2.val)).card : ℚ) := h_obj
    rw [div_le_iff₀ h_denom] at h_le_ge
    linarith [h_le_ge]
  have h_cov_bound_nat : (2 * r + 3) * covered3Card G M1 M2 M3 ≥
      (r + 2) * matchingUnionCard G M1 M2 + (r + 1) * G.edgeFinset.card := by
    exact_mod_cast h_cov_bound_q
  exact hierarchy_three_matching_covering_arithmetic r (matchingUnionCard G M1 M2)
    G.edgeFinset.card (covered3Card G M1 M2 M3) h_union_KKN h_cov_bound_nat

/-- Priority 4: Structural hierarchy theorem for bridgeless cubic graphs. -/
theorem hierarchy_three_matchings_structural (G : SimpleGraph V) [DecidableRel G.Adj]
    (r : ℕ) (hr : r ≥ 2) (hC : IsCubic G) (hB : SimpleGraph.HasNoBridge G)
    (hH : HierarchyBoundaryCondition G r) :
    ∃ M1 M2 M3 : Cubic.Matching.PerfectMatchingEdges G,
      (12 * r ^ 2 + 24 * r + 9) * covered3Card G M1 M2 M3 ≥
        (10 * r ^ 2 + 18 * r + 5) * G.edgeFinset.card := by
  have hOdd := oddBoundaryGeThree_of_hasNoBridge G hC hB
  obtain ⟨M1, hM1_3⟩ := kkn_first_matching G hC hOdd
  obtain ⟨M2, M3, _, h_cov⟩ := hierarchy_three_matchings G r hr hC hOdd hH M1 hM1_3
  exact ⟨M1, M2, M3, h_cov⟩

/-- The `r = 2` instance used immediately after `thm:cc6lower` in the
paper.  Its cut hypothesis is vacuous, so every bridgeless cubic graph has
three perfect matchings covering at least `27/35` of its edges.  The first
two inequalities retain the unsimplified constants from the hierarchy
theorem, while the last one is the reduced ratio. -/
theorem hierarchy_r2_unconditional (G : SimpleGraph V) [DecidableRel G.Adj]
    (hC : IsCubic G) (hB : SimpleGraph.HasNoBridge G) :
    ∃ M1 M2 M3 : Cubic.Matching.PerfectMatchingEdges G,
      15 * (M1.val ∪ M2.val).card ≥ 9 * G.edgeFinset.card ∧
      105 * (M1.val ∪ M2.val ∪ M3.val).card ≥ 81 * G.edgeFinset.card ∧
      35 * (M1.val ∪ M2.val ∪ M3.val).card ≥ 27 * G.edgeFinset.card := by
  have hH : HierarchyBoundaryCondition G 2 := hierarchy_r2_holds G
  have hOdd := oddBoundaryGeThree_of_hasNoBridge G hC hB
  obtain ⟨M1, hM1_3⟩ := kkn_first_matching G hC hOdd
  obtain ⟨M2, M3, hPair, hTriple⟩ :=
    hierarchy_three_matchings G 2 (by norm_num) hC hOdd hH M1 hM1_3
  simp only [matchingUnionCard, covered3Card] at hPair hTriple
  exact ⟨M1, M2, M3, by omega, by omega, by omega⟩

/-- Priority 4: Parameterized near-spanning cycle support bound for any pair satisfying
    the level-r union bound: (2r + 1) * |supp(M1 Δ M2)| >= 2r * |V|. -/
theorem hierarchy_cycle_packing (G : SimpleGraph V) [DecidableRel G.Adj]
    (r : ℕ) (hC : IsCubic G) (M1 M2 : Cubic.Matching.PerfectMatchingEdges G)
    (hU : 3 * (2 * r + 1) * matchingUnionCard G M1 M2 ≥ (4 * r + 1) * G.edgeFinset.card) :
    (2 * r + 1) * (symmDiffSupport G M1 M2).card ≥ 2 * r * Fintype.card V := by
  have h_supp_card := symmDiffSupport_card G M1 M2
  have h_edge : 2 * G.edgeFinset.card = 3 * Fintype.card V := cubic_edge_count G hC
  have h_union : matchingUnionCard G M1 M2 + matchingInterCard G M1 M2 = Fintype.card V :=
    union_inter_card G M1 M2
  exact hierarchy_two_matching_arithmetic r (Fintype.card V) G.edgeFinset.card
    (matchingUnionCard G M1 M2) (matchingInterCard G M1 M2)
    (symmDiffSupport G M1 M2).card h_edge h_union hU h_supp_card

/-- Priority 4: Certified even-cycle packing under the level-r union bound. -/
theorem hierarchy_certified_even_cycle_packing (G : SimpleGraph V) [DecidableRel G.Adj]
    (r : ℕ) (hC : IsCubic G) (M1 M2 : Cubic.Matching.PerfectMatchingEdges G)
    (hU : 3 * (2 * r + 1) * matchingUnionCard G M1 M2 ≥ (4 * r + 1) * G.edgeFinset.card) :
    ∃ C : EvenCyclePacking G, (2 * r + 1) * C.support.card ≥ 2 * r * Fintype.card V := by
  have h_supp := hierarchy_cycle_packing G r hC M1 M2 hU
  let C := evenCyclePackingOfMatchings G M1 M2
  refine ⟨C, ?_⟩
  exact h_supp

end SnarkBounds
