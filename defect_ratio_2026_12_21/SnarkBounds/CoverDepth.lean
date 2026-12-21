module

public import SnarkBounds.MatchingFamilies
public import Cubic.Matching.External.Edmonds
public import Cubic.Basic
public import Mathlib.Data.Finset.Sort
public import Mathlib.Data.Finset.Sort

@[expose] public section


namespace SnarkBounds

open SimpleGraph Finset

variable {V : Type*} [Fintype V] [DecidableEq V]

-- Work Package 2B: Five-cover depth formula and consequences (eq:fivecover).

/-- A vertex has local depth profile (3,1,1) under a 5-cover if one incident edge has depth 3
    and two have depth 1. -/
def IsTypeRVertex (G : SimpleGraph V) [DecidableRel G.Adj] (F : MatchingFamily G 5) (v : V) : Prop :=
  ∃ e1 e2 e3 : Sym2 V,
    (G.edgeFinset.filter (fun e => v ∈ e) = {e1, e2, e3}) ∧
      (e1 ≠ e2) ∧ (e2 ≠ e3) ∧ (e1 ≠ e3) ∧
        (edgeDepth G 5 F e1 = 3) ∧ (edgeDepth G 5 F e2 = 1) ∧ (edgeDepth G 5 F e3 = 1)

/-- Count of vertices with depth partition (3,1,1) under a 5-cover. -/
noncomputable def countTypeRVertices (G : SimpleGraph V) [DecidableRel G.Adj]
    (F : MatchingFamily G 5) : ℕ :=
  haveI : DecidablePred (fun v => IsTypeRVertex G F v) := Classical.decPred _
  (Finset.univ.filter (fun v => IsTypeRVertex G F v)).card

/-- The depth-d edge sets of a matching family. -/
def depthEdgeSet (G : SimpleGraph V) [DecidableRel G.Adj] (k : ℕ) (F : MatchingFamily G k) (d : ℕ) : Finset (Sym2 V) :=
  G.edgeFinset.filter (fun e => edgeDepth G k F e = d)

/-- The 3-element subfamily of a 5-family of perfect matchings indexed by a
    3-element index subset of Fin 5. -/
def subfamilyOfSubset5 (G : SimpleGraph V) [DecidableRel G.Adj]
    (F : MatchingFamily G 5) (s : Finset (Fin 5)) : MatchingFamily G 3 :=
  fun i => if h : s.card = 3 then F ↑(s.orderIsoOfFin h i) else F ⟨0, by omega⟩

/-- An edge is covered by the subfamily of s iff some matching indexed by s contains it. -/
lemma mem_familyUnion_subfamilyOfSubset5 (G : SimpleGraph V) [DecidableRel G.Adj]
    (F : MatchingFamily G 5) (s : Finset (Fin 5)) (hs : s.card = 3)
    (e : Sym2 V) :
    e ∈ familyUnion G 3 (subfamilyOfSubset5 G F s) ↔ ∃ i ∈ s, e ∈ (F i).val := by
  have h_eq : subfamilyOfSubset5 G F s = fun i => F ↑(s.orderIsoOfFin hs i) := by
    funext i
    simp only [subfamilyOfSubset5, dite_eq_left hs]
  simp only [familyUnion, mem_biUnion, mem_univ, true_and, h_eq]
  constructor
  · rintro ⟨j, hj⟩
    exact ⟨↑(s.orderIsoOfFin hs j), (s.orderIsoOfFin hs j).2, hj⟩
  · rintro ⟨i, hi, hei⟩
    refine ⟨(s.orderIsoOfFin hs).symm ⟨i, hi⟩, ?_⟩
    have h_symm : s.orderIsoOfFin hs ((s.orderIsoOfFin hs).symm ⟨i, hi⟩) = ⟨i, hi⟩ :=
      (s.orderIsoOfFin hs).apply_symm_apply ⟨i, hi⟩
    simp only [h_symm]
    exact hei

/-- Number of 3-subfamilies of a 5-family covering an edge of given depth. -/
lemma five_cover_covered_count (G : SimpleGraph V) [DecidableRel G.Adj]
    (F : MatchingFamily G 5) (e : Sym2 V) (_he : e ∈ G.edgeFinset) :
    ((Finset.univ.powersetCard 3 : Finset (Finset (Fin 5))).filter
      (fun s => e ∈ familyUnion G 3 (subfamilyOfSubset5 G F s))).card =
      10 - Nat.choose (5 - edgeDepth G 5 F e) 3 := by
  classical
  set Se : Finset (Fin 5) := Finset.univ.filter (fun i => e ∈ (F i).val) with hSe_def
  have hSe_card : Se.card = edgeDepth G 5 F e := rfl
  have h_univ : (Finset.univ : Finset (Fin 5)).card = 5 := by simp
  have h_comp_card : (Finset.univ \ Se).card = 5 - edgeDepth G 5 F e := by
    rw [Finset.card_sdiff, Finset.inter_univ, h_univ, hSe_card]
  have h_split :
      ((Finset.univ.powersetCard 3 : Finset (Finset (Fin 5))).filter
        (fun s => e ∈ familyUnion G 3 (subfamilyOfSubset5 G F s))).card +
      ((Finset.univ.powersetCard 3 : Finset (Finset (Fin 5))).filter
        (fun s => ¬ e ∈ familyUnion G 3 (subfamilyOfSubset5 G F s))).card
      = (Finset.univ.powersetCard 3 : Finset (Finset (Fin 5))).card := by
    have h_u : (Finset.univ.powersetCard 3 : Finset (Finset (Fin 5))).filter
        (fun s => e ∈ familyUnion G 3 (subfamilyOfSubset5 G F s)) ∪
        (Finset.univ.powersetCard 3 : Finset (Finset (Fin 5))).filter
        (fun s => ¬ e ∈ familyUnion G 3 (subfamilyOfSubset5 G F s))
        = Finset.univ.powersetCard 3 := by
      ext s
      simp only [mem_union, mem_filter]
      by_cases hs : e ∈ familyUnion G 3 (subfamilyOfSubset5 G F s) <;> simp [hs]
    have h_d : Disjoint
        ((Finset.univ.powersetCard 3 : Finset (Finset (Fin 5))).filter
          (fun s => e ∈ familyUnion G 3 (subfamilyOfSubset5 G F s)))
        ((Finset.univ.powersetCard 3 : Finset (Finset (Fin 5))).filter
          (fun s => ¬ e ∈ familyUnion G 3 (subfamilyOfSubset5 G F s))) := by
      rw [Finset.disjoint_right]
      intro a ha
      simp only [mem_filter] at ha ⊢
      tauto
    have h_card : ((Finset.univ.powersetCard 3 : Finset (Finset (Fin 5))).filter
        (fun s => e ∈ familyUnion G 3 (subfamilyOfSubset5 G F s)) ∪
        (Finset.univ.powersetCard 3 : Finset (Finset (Fin 5))).filter
        (fun s => ¬ e ∈ familyUnion G 3 (subfamilyOfSubset5 G F s))).card
        = ((Finset.univ.powersetCard 3 : Finset (Finset (Fin 5))).filter
            (fun s => e ∈ familyUnion G 3 (subfamilyOfSubset5 G F s))).card +
          ((Finset.univ.powersetCard 3 : Finset (Finset (Fin 5))).filter
            (fun s => ¬ e ∈ familyUnion G 3 (subfamilyOfSubset5 G F s))).card :=
      Finset.card_union_of_disjoint h_d
    rw [h_u] at h_card
    exact h_card.symm
  have h_avoid_mem : ∀ s : Finset (Fin 5),
      (s ∈ (Finset.univ.powersetCard 3 : Finset (Finset (Fin 5))).filter
        (fun s => ¬ e ∈ familyUnion G 3 (subfamilyOfSubset5 G F s)) ↔
       s ∈ (Finset.univ \ Se).powersetCard 3) := by
    intro s
    by_cases hs : s.card = 3
    · have hcov := mem_familyUnion_subfamilyOfSubset5 G F s hs e
      simp only [mem_filter, Finset.mem_powersetCard, hcov, hSe_def]
      constructor
      · rintro ⟨⟨_, _⟩, hall⟩
        refine ⟨?_, hs⟩
        intro i hi
        have hne : e ∉ (F i).val := fun hc => hall ⟨i, hi, hc⟩
        simp only [Finset.mem_sdiff, mem_univ, true_and, Finset.mem_filter]
        exact hne
      · rintro ⟨hsub, _⟩
        refine ⟨⟨Finset.subset_univ s, hs⟩, ?_⟩
        intro h
        obtain ⟨i, hi, hfi⟩ := h
        have hmem : i ∈ Finset.univ \ Se := hsub hi
        simp only [Finset.mem_sdiff, mem_univ, true_and, hSe_def,
          Finset.mem_filter] at hmem
        exact hmem hfi
    · constructor
      · intro h
        have hcard := (Finset.mem_powersetCard.mp (Finset.mem_filter.mp h).1).2
        exact (hs hcard).elim
      · intro h
        have hcard := (Finset.mem_powersetCard.mp h).2
        exact (hs hcard).elim
  have h_avoid_eq :
      ((Finset.univ.powersetCard 3 : Finset (Finset (Fin 5))).filter
        (fun s => ¬ e ∈ familyUnion G 3 (subfamilyOfSubset5 G F s)))
      = (Finset.univ \ Se).powersetCard 3 := Finset.ext h_avoid_mem
  have h_avoid_card :
      ((Finset.univ.powersetCard 3 : Finset (Finset (Fin 5))).filter
        (fun s => ¬ e ∈ familyUnion G 3 (subfamilyOfSubset5 G F s))).card
      = Nat.choose (5 - edgeDepth G 5 F e) 3 := by
    rw [h_avoid_eq, Finset.card_powersetCard, h_comp_card]
  have h_total : (Finset.univ.powersetCard 3 : Finset (Finset (Fin 5))).card = 10 := by
    have : (Finset.univ.powersetCard 3 : Finset (Finset (Fin 5))).card = Nat.choose 5 3 := by
      rw [Finset.card_powersetCard, h_univ]
    have h_c : Nat.choose 5 3 = 10 := by decide
    rw [this, h_c]
  omega

/-- Sum of edge indicators for a subfamily. -/
lemma coveredBy_eq_sum_indicator5 (G : SimpleGraph V) [DecidableRel G.Adj]
    (F : MatchingFamily G 5) (s : Finset (Fin 5)) :
    coveredBy G 3 (subfamilyOfSubset5 G F s) =
      ∑ e ∈ G.edgeFinset, (if e ∈ familyUnion G 3 (subfamilyOfSubset5 G F s) then (1:ℕ) else 0) := by
  classical
  have h_sub : familyUnion G 3 (subfamilyOfSubset5 G F s) ⊆ G.edgeFinset := by
    intro e he
    simp only [familyUnion, mem_biUnion, mem_univ, true_and] at he
    obtain ⟨i, hi⟩ := he
    exact (subfamilyOfSubset5 G F s i).property.1 hi
  have h_eq : G.edgeFinset.filter (fun e => e ∈ familyUnion G 3 (subfamilyOfSubset5 G F s)) =
      familyUnion G 3 (subfamilyOfSubset5 G F s) := by
    ext e; simp only [mem_filter]; constructor
    · rintro ⟨_, he⟩; exact he
    · intro he; exact ⟨h_sub he, he⟩
  calc coveredBy G 3 (subfamilyOfSubset5 G F s)
      = (G.edgeFinset.filter (fun e => e ∈ familyUnion G 3 (subfamilyOfSubset5 G F s))).card := by
        rw [h_eq]; rfl
    _ = ∑ e ∈ G.edgeFinset, (if e ∈ familyUnion G 3 (subfamilyOfSubset5 G F s) then (1:ℕ) else 0) :=
        filter_card_eq_sum_ite G.edgeFinset (fun e => e ∈ familyUnion G 3 (subfamilyOfSubset5 G F s))

lemma two_mul_sum_edgeDepth_five (G : SimpleGraph V) [DecidableRel G.Adj] (F : MatchingFamily G 5) :
    2 * (∑ e ∈ G.edgeFinset, edgeDepth G 5 F e) = 5 * Fintype.card V := by
  classical
  have h1 : (∑ e ∈ G.edgeFinset, edgeDepth G 5 F e) =
      ∑ e ∈ G.edgeFinset, ∑ i : Fin 5, (if e ∈ (F i).val then 1 else 0) := by
    apply Finset.sum_congr rfl; intro e _; exact filter_card_eq_sum_ite Finset.univ (fun i => e ∈ (F i).val)
  rw [h1, Finset.sum_comm]
  have h2 : ∀ i : Fin 5, (∑ e ∈ G.edgeFinset, (if e ∈ (F i).val then 1 else 0)) = (F i).val.card := by
    intro i
    have h_sub : (F i).val ⊆ G.edgeFinset := (F i).property.1
    have h_filt : G.edgeFinset.filter (fun e => e ∈ (F i).val) = (F i).val := by
      ext e
      simp only [mem_filter]
      constructor
      · rintro ⟨_, h⟩; exact h
      · intro h; exact ⟨h_sub h, h⟩
    calc (∑ e ∈ G.edgeFinset, (if e ∈ (F i).val then 1 else 0))
        = (G.edgeFinset.filter (fun e => e ∈ (F i).val)).card := by
          rw [filter_card_eq_sum_ite]
      _ = (F i).val.card := by rw [h_filt]
  have h_sum_each : (∑ i : Fin 5, ∑ e ∈ G.edgeFinset, (if e ∈ (F i).val then 1 else 0)) = ∑ i : Fin 5, (F i).val.card :=
    Finset.sum_congr rfl (fun i _ => h2 i)
  rw [h_sum_each]
  have h4 : ∀ i : Fin 5, 2 * (F i).val.card = Fintype.card V := by
    intro i; exact matching_card_eq G (F i)
  have h5 : ∑ i : Fin 5, (2 * (F i).val.card) = ∑ i : Fin 5, Fintype.card V :=
    Finset.sum_congr rfl (fun i _ => h4 i)
  rw [← Finset.mul_sum, Finset.sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at h5
  linarith

lemma incident_sum_edgeDepth_five (G : SimpleGraph V) [DecidableRel G.Adj]
    (F : MatchingFamily G 5) (v : V) :
    (∑ e ∈ SimpleGraph.incident G v, edgeDepth G 5 F e) = 5 := by
  dsimp [edgeDepth]
  have h_swap : (∑ x ∈ SimpleGraph.incident G v, (Finset.univ.filter (fun i : Fin 5 => x ∈ (F i).val)).card) =
      ∑ i : Fin 5, ((SimpleGraph.incident G v).filter (fun x => x ∈ (F i).val)).card := by
    have h1 : (∑ x ∈ SimpleGraph.incident G v, (Finset.univ.filter (fun i : Fin 5 => x ∈ (F i).val)).card) =
        ∑ x ∈ SimpleGraph.incident G v, ∑ i : Fin 5, (if x ∈ (F i).val then 1 else 0) := by
      apply Finset.sum_congr rfl; intro x _; exact Finset.card_filter _ Finset.univ
    rw [h1, Finset.sum_comm]
    apply Finset.sum_congr rfl; intro i _
    have h2 := (Finset.card_filter (fun x => x ∈ (F i).val) (SimpleGraph.incident G v)).symm
    rw [h2]
  rw [h_swap]
  have h_each_i : ∀ i : Fin 5, ((SimpleGraph.incident G v).filter (fun x => x ∈ (F i).val)).card = 1 := by
    intro i
    have hM := (F i).property.2 v
    have h_sub : (F i).val ⊆ G.edgeFinset := (F i).property.1
    have h_eq : ((SimpleGraph.incident G v).filter (fun x => x ∈ (F i).val)) = ((F i).val.filter (fun x => v ∈ x)) := by
      ext x; simp only [mem_filter, SimpleGraph.incident]; constructor
      · rintro ⟨⟨hxG, hxv⟩, hxF⟩; exact ⟨hxF, hxv⟩
      · rintro ⟨hxF, hxv⟩; exact ⟨⟨h_sub hxF, hxv⟩, hxF⟩
    rw [h_eq, hM]
  have h_sum_ones : (∑ i : Fin 5, ((SimpleGraph.incident G v).filter (fun x => x ∈ (F i).val)).card) = ∑ i : Fin 5, 1 :=
    Finset.sum_congr rfl (fun i _ => h_each_i i)
  rw [h_sum_ones, Finset.sum_const, card_univ, Fintype.card_fin]
  rfl

/-- For each vertex v, the number of incident depth-3 edges is at most 1 if v is of type R, and 0 otherwise. -/
lemma incident_depth_three_le_type_R (G : SimpleGraph V) [DecidableRel G.Adj]
    (hC : IsCubic G) (F : MatchingFamily G 5) (h_cov : familyUnion G 5 F = G.edgeFinset) (v : V) :
    letI : Decidable (IsTypeRVertex G F v) := Classical.propDecidable _
    ((SimpleGraph.incident G v).filter (fun e => edgeDepth G 5 F e = 3)).card ≤
      if IsTypeRVertex G F v then 1 else 0 := by
  classical
  have : Decidable (IsTypeRVertex G F v) := Classical.propDecidable _
  by_cases h_empty : ((SimpleGraph.incident G v).filter (fun e => edgeDepth G 5 F e = 3)).card = 0
  · rw [h_empty]; split_ifs <;> omega
  · have h_pos : ((SimpleGraph.incident G v).filter (fun e => edgeDepth G 5 F e = 3)).card > 0 := by omega
    obtain ⟨e1, he1⟩ := Finset.card_pos.mp h_pos
    have he1_inc : e1 ∈ SimpleGraph.incident G v := (mem_filter.mp he1).1
    have he1_d3 : edgeDepth G 5 F e1 = 3 := (mem_filter.mp he1).2
    have h_deg : (SimpleGraph.incident G v).card = 3 := hC v
    have h_rem : ((SimpleGraph.incident G v) \ {e1}).card = 2 := by
      have h_sub : {e1} ⊆ SimpleGraph.incident G v := singleton_subset_iff.mpr he1_inc
      rw [Finset.card_sdiff, Finset.inter_eq_left.mpr h_sub, h_deg, card_singleton]
    obtain ⟨e2, e3, hne23, h_eq_rem⟩ := card_eq_two.mp h_rem
    have he2_in : e2 ∈ SimpleGraph.incident G v := (mem_sdiff.mp (by rw [h_eq_rem]; exact mem_insert_self e2 _)).1
    have he3_in : e3 ∈ SimpleGraph.incident G v := (mem_sdiff.mp (by rw [h_eq_rem]; exact mem_insert_of_mem (mem_singleton_self e3))).1
    have hne12 : e1 ≠ e2 := by
      intro h; subst h; have := (mem_sdiff.mp (by rw [h_eq_rem]; exact mem_insert_self e1 _)).2
      exact this (mem_singleton_self e1)
    have hne13 : e1 ≠ e3 := by
      intro h; subst h; have := (mem_sdiff.mp (by rw [h_eq_rem]; exact mem_insert_of_mem (mem_singleton_self e1))).2
      exact this (mem_singleton_self e1)
    have h_each_ge : ∀ e ∈ SimpleGraph.incident G v, edgeDepth G 5 F e ≥ 1 := by
      intro e he
      have heG : e ∈ G.edgeFinset := (mem_filter.mp he).1
      have heU : e ∈ familyUnion G 5 F := by rw [h_cov]; exact heG
      dsimp [familyUnion] at heU
      simp only [mem_biUnion, mem_univ, true_and] at heU
      obtain ⟨i, hi⟩ := heU
      dsimp [edgeDepth]
      have : (Finset.univ.filter (fun j : Fin 5 => e ∈ (F j).val)).Nonempty := ⟨i, mem_filter.mpr ⟨mem_univ i, hi⟩⟩
      exact Finset.card_pos.mpr this
    have he2_ge1 := h_each_ge e2 he2_in
    have he3_ge1 := h_each_ge e3 he3_in
    have h_sum_I := incident_sum_edgeDepth_five G F v
    have h_inc_eq : SimpleGraph.incident G v = {e1, e2, e3} := by
      have : SimpleGraph.incident G v = {e1} ∪ ((SimpleGraph.incident G v) \ {e1}) := (Finset.union_sdiff_of_subset (singleton_subset_iff.mpr he1_inc)).symm
      rw [this, h_eq_rem]
      rfl
    have h_sum_all : (∑ x ∈ SimpleGraph.incident G v, edgeDepth G 5 F x) =
        edgeDepth G 5 F e1 + edgeDepth G 5 F e2 + edgeDepth G 5 F e3 := by
      rw [h_inc_eq]
      have h_ne1 : e1 ∉ ({e2, e3} : Finset (Sym2 V)) := by
        simp only [mem_insert, mem_singleton, not_or]; exact ⟨hne12, hne13⟩
      have h_ne2 : e2 ∉ ({e3} : Finset (Sym2 V)) := by
        simp only [mem_singleton]; exact hne23
      rw [sum_insert h_ne1, sum_insert h_ne2, sum_singleton, add_assoc]
    rw [h_sum_all, he1_d3] at h_sum_I
    have he2_d1 : edgeDepth G 5 F e2 = 1 := by omega
    have he3_d1 : edgeDepth G 5 F e3 = 1 := by omega
    have h_typeR : IsTypeRVertex G F v := by
      refine ⟨e1, e2, e3, ?_, hne12, hne23, hne13, he1_d3, he2_d1, he3_d1⟩
      have : (G.edgeFinset.filter (fun e => v ∈ e)) = SimpleGraph.incident G v := rfl
      rw [this, h_inc_eq]
    have h_only_e1 : ((SimpleGraph.incident G v).filter (fun e => edgeDepth G 5 F e = 3)) = {e1} := by
      ext x
      simp only [mem_filter, mem_singleton, h_inc_eq, mem_insert]
      constructor
      · rintro ⟨h_in, h_d3⟩
        rcases h_in with rfl | rfl | rfl
        · rfl
        · omega
        · omega
      · rintro rfl
        exact ⟨by simp, he1_d3⟩
    rw [ite_eq_left h_typeR, h_only_e1, card_singleton]

/-- The sum of incident depth-3 edge counts over all vertices is twice the number of depth-3 edges. -/
lemma sum_incident_depth_three_eq_two_mul (G : SimpleGraph V) [DecidableRel G.Adj]
    (F : MatchingFamily G 5) :
    ∑ v ∈ (Finset.univ : Finset V), ((SimpleGraph.incident G v).filter (fun e => edgeDepth G 5 F e = 3)).card =
      2 * (G.edgeFinset.filter (fun e => edgeDepth G 5 F e = 3)).card := by
  classical
  have h1 : (∑ v ∈ (Finset.univ : Finset V), ((SimpleGraph.incident G v).filter (fun e => edgeDepth G 5 F e = 3)).card) =
      ∑ v ∈ (Finset.univ : Finset V), ∑ e ∈ G.edgeFinset.filter (fun e => edgeDepth G 5 F e = 3),
        (if v ∈ e then 1 else 0) := by
    apply Finset.sum_congr rfl
    intro v _
    have h_eq : ((SimpleGraph.incident G v).filter (fun e => edgeDepth G 5 F e = 3)) =
        (G.edgeFinset.filter (fun e => edgeDepth G 5 F e = 3)).filter (fun e => v ∈ e) := by
      ext e; simp only [mem_filter, SimpleGraph.incident]; tauto
    rw [h_eq, filter_card_eq_sum_ite]
  rw [h1, Finset.sum_comm]
  have h2 : ∀ e ∈ G.edgeFinset.filter (fun e => edgeDepth G 5 F e = 3),
      (∑ v ∈ (Finset.univ : Finset V), (if v ∈ e then (1:ℕ) else 0)) = 2 := by
    intro e he
    have heG : e ∈ G.edgeFinset := (mem_filter.mp he).1
    obtain ⟨u, w, huv⟩ := sym2_exists e
    have h_adj : G.Adj u w := by
      rw [huv] at heG
      exact (mem_edgeFinset.mp heG)
    have hne : u ≠ w := h_adj.ne
    have h_two : (Finset.univ.filter (fun v => v ∈ s(u, w))).card = 2 := by
      have h_eq : (Finset.univ.filter (fun v => v ∈ s(u, w))) = {u, w} := by
        ext v; simp only [mem_filter, mem_univ, true_and, Sym2.mem_iff, mem_insert, mem_singleton]
      rw [h_eq, Finset.card_insert_of_notMem (by simp [hne]), card_singleton]
    have h_eq_e : (Finset.univ.filter (fun v => v ∈ e)) = (Finset.univ.filter (fun v => v ∈ s(u, w))) := by
      rw [huv]
    rw [← filter_card_eq_sum_ite, h_eq_e, h_two]
  have h3 : (∑ e ∈ G.edgeFinset.filter (fun e => edgeDepth G 5 F e = 3),
      ∑ v ∈ (Finset.univ : Finset V), (if v ∈ e then 1 else 0)) =
      ∑ _e ∈ G.edgeFinset.filter (fun e => edgeDepth G 5 F e = 3), 2 :=
    Finset.sum_congr rfl h2
  rw [h3, Finset.sum_const, nsmul_eq_mul, mul_comm, Nat.cast_id]

/-- Twice the number of depth-3 edges is at most countTypeRVertices G F. -/
lemma two_mul_card_depth_three_le_type_R (G : SimpleGraph V) [DecidableRel G.Adj]
    (hC : IsCubic G) (F : MatchingFamily G 5) (h_cov : familyUnion G 5 F = G.edgeFinset) :
    2 * (G.edgeFinset.filter (fun e => edgeDepth G 5 F e = 3)).card ≤ countTypeRVertices G F := by
  classical
  rw [← sum_incident_depth_three_eq_two_mul G F]
  have h_le : (∑ v ∈ (Finset.univ : Finset V), ((SimpleGraph.incident G v).filter (fun e => edgeDepth G 5 F e = 3)).card) ≤
      ∑ v ∈ (Finset.univ : Finset V), (if IsTypeRVertex G F v then 1 else 0) :=
    Finset.sum_le_sum (fun v _ => incident_depth_three_le_type_R G hC F h_cov v)
  have h_R_eq : (∑ v ∈ (Finset.univ : Finset V), (if IsTypeRVertex G F v then 1 else 0)) = countTypeRVertices G F := by
    dsimp [countTypeRVertices]
    exact (filter_card_eq_sum_ite Finset.univ (fun v => IsTypeRVertex G F v)).symm
  rw [h_R_eq] at h_le
  exact h_le

/-- Every edge in a cubic graph covered by 5 matchings has depth at most 3. -/
lemma edgeDepth_le_three (G : SimpleGraph V) [DecidableRel G.Adj]
    (hC : IsCubic G) (F : MatchingFamily G 5) (h_cov : familyUnion G 5 F = G.edgeFinset)
    (e : Sym2 V) (he : e ∈ G.edgeFinset) : edgeDepth G 5 F e ≤ 3 := by
  classical
  obtain ⟨u, _w, huv⟩ := sym2_exists e
  have he_in : e ∈ SimpleGraph.incident G u := by
    rw [SimpleGraph.incident, mem_filter]
    refine ⟨he, ?_⟩
    rw [huv]
    simp only [Sym2.mem_iff, true_or]
  have h_deg : (SimpleGraph.incident G u).card = 3 := hC u
  have h_rem : ((SimpleGraph.incident G u) \ {e}).card = 2 := by
    have h_sub : {e} ⊆ SimpleGraph.incident G u := singleton_subset_iff.mpr he_in
    rw [Finset.card_sdiff, Finset.inter_eq_left.mpr h_sub, h_deg, card_singleton]
  obtain ⟨e2, e3, hne23, h_eq_rem⟩ := card_eq_two.mp h_rem
  have he2_in : e2 ∈ SimpleGraph.incident G u := (mem_sdiff.mp (by rw [h_eq_rem]; exact mem_insert_self e2 _)).1
  have he3_in : e3 ∈ SimpleGraph.incident G u := (mem_sdiff.mp (by rw [h_eq_rem]; exact mem_insert_of_mem (mem_singleton_self e3))).1
  have h_each_ge : ∀ x ∈ SimpleGraph.incident G u, edgeDepth G 5 F x ≥ 1 := by
    intro x hx
    have hxG : x ∈ G.edgeFinset := (mem_filter.mp hx).1
    have hxU : x ∈ familyUnion G 5 F := by rw [h_cov]; exact hxG
    dsimp [familyUnion] at hxU
    simp only [mem_biUnion, mem_univ, true_and] at hxU
    obtain ⟨i, hi⟩ := hxU
    dsimp [edgeDepth]
    have : (Finset.univ.filter (fun j : Fin 5 => x ∈ (F j).val)).Nonempty := ⟨i, mem_filter.mpr ⟨mem_univ i, hi⟩⟩
    exact Finset.card_pos.mpr this
  have he2_ge1 := h_each_ge e2 he2_in
  have he3_ge1 := h_each_ge e3 he3_in
  have h_sum_I := incident_sum_edgeDepth_five G F u
  have h_inc_eq : SimpleGraph.incident G u = {e, e2, e3} := by
    have : SimpleGraph.incident G u = {e} ∪ ((SimpleGraph.incident G u) \ {e}) := (Finset.union_sdiff_of_subset (singleton_subset_iff.mpr he_in)).symm
    rw [this, h_eq_rem]
    rfl
  have hne12 : e ≠ e2 := by
    intro h; subst h; have := (mem_sdiff.mp (by rw [h_eq_rem]; exact mem_insert_self e _)).2
    exact this (mem_singleton_self e)
  have hne13 : e ≠ e3 := by
    intro h; subst h; have := (mem_sdiff.mp (by rw [h_eq_rem]; exact mem_insert_of_mem (mem_singleton_self e))).2
    exact this (mem_singleton_self e)
  have h_sum_all : (∑ x ∈ SimpleGraph.incident G u, edgeDepth G 5 F x) =
      edgeDepth G 5 F e + edgeDepth G 5 F e2 + edgeDepth G 5 F e3 := by
    rw [h_inc_eq]
    have h_ne1 : e ∉ ({e2, e3} : Finset (Sym2 V)) := by
      simp only [mem_insert, mem_singleton, not_or]; exact ⟨hne12, hne13⟩
    have h_ne2 : e2 ∉ ({e3} : Finset (Sym2 V)) := by
      simp only [mem_singleton]; exact hne23
    rw [sum_insert h_ne1, sum_insert h_ne2, sum_singleton, add_assoc]
  rw [h_sum_all] at h_sum_I
  omega

/-- Theorem: Averaging the 10 three-subfamilies of a 5-cover gives
    10 * maxCovered G 3 >= 12 * |V| - countTypeRVertices G F. -/
theorem five_cover_subfamily_coverage (G : SimpleGraph V) [DecidableRel G.Adj]
    (hC : IsCubic G) (F : MatchingFamily G 5)
    (h_cov : familyUnion G 5 F = G.edgeFinset) :
    10 * maxCovered G 3 ≥ 12 * (Fintype.card V) - countTypeRVertices G F := by
  classical
  have h_sum_le : ∑ s ∈ (Finset.univ.powersetCard 3 : Finset (Finset (Fin 5))),
      coveredBy G 3 (subfamilyOfSubset5 G F s) ≤ 10 * maxCovered G 3 := by
    have h_step : (∑ s ∈ (Finset.univ.powersetCard 3 : Finset (Finset (Fin 5))),
        coveredBy G 3 (subfamilyOfSubset5 G F s)) ≤
        ∑ _s ∈ (Finset.univ.powersetCard 3 : Finset (Finset (Fin 5))), maxCovered G 3 :=
      Finset.sum_le_sum
        (fun (s : Finset (Fin 5))
          (_ : s ∈ (Finset.univ.powersetCard 3 : Finset (Finset (Fin 5)))) =>
          coveredBy_le_maxCovered G 3 (subfamilyOfSubset5 G F s))
    have h_card : (Finset.univ.powersetCard 3 : Finset (Finset (Fin 5))).card = 10 := by
      have : (Finset.univ.powersetCard 3 : Finset (Finset (Fin 5))).card = Nat.choose 5 3 := by
        rw [Finset.card_powersetCard]; simp
      have h_c : Nat.choose 5 3 = 10 := by decide
      rw [this, h_c]
    have h_const : ∑ _s ∈ (Finset.univ.powersetCard 3 : Finset (Finset (Fin 5))),
        maxCovered G 3
        = (Finset.univ.powersetCard 3 : Finset (Finset (Fin 5))).card * maxCovered G 3 := by
      rw [Finset.sum_const, nsmul_eq_mul, Nat.cast_id]
    rw [h_card] at h_const
    exact h_step.trans (le_of_eq h_const)
  have h_interchange : (∑ s ∈ (Finset.univ.powersetCard 3 : Finset (Finset (Fin 5))),
      coveredBy G 3 (subfamilyOfSubset5 G F s)) =
      ∑ e ∈ G.edgeFinset, ((Finset.univ.powersetCard 3 : Finset (Finset (Fin 5))).filter
        (fun s => e ∈ familyUnion G 3 (subfamilyOfSubset5 G F s))).card := by
    have h_rw : (∑ s ∈ (Finset.univ.powersetCard 3 : Finset (Finset (Fin 5))),
        coveredBy G 3 (subfamilyOfSubset5 G F s)) =
        ∑ s ∈ (Finset.univ.powersetCard 3 : Finset (Finset (Fin 5))),
          ∑ e ∈ G.edgeFinset, (if e ∈ familyUnion G 3 (subfamilyOfSubset5 G F s) then 1 else 0) :=
      Finset.sum_congr rfl (fun s _ => coveredBy_eq_sum_indicator5 G F s)
    rw [h_rw, Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro e _
    exact (filter_card_eq_sum_ite (Finset.univ.powersetCard 3)
      (fun s => e ∈ familyUnion G 3 (subfamilyOfSubset5 G F s))).symm
  have h_each_count : ∀ e ∈ G.edgeFinset,
      ((Finset.univ.powersetCard 3 : Finset (Finset (Fin 5))).filter
        (fun s => e ∈ familyUnion G 3 (subfamilyOfSubset5 G F s))).card =
        10 - Nat.choose (5 - edgeDepth G 5 F e) 3 :=
    fun e he => five_cover_covered_count G F e he
  have h_sum_counts : (∑ e ∈ G.edgeFinset,
      ((Finset.univ.powersetCard 3 : Finset (Finset (Fin 5))).filter
        (fun s => e ∈ familyUnion G 3 (subfamilyOfSubset5 G F s))).card) =
      ∑ e ∈ G.edgeFinset, (10 - Nat.choose (5 - edgeDepth G 5 F e) 3) :=
    Finset.sum_congr rfl h_each_count
  have h_pointwise_2x : ∀ e ∈ G.edgeFinset,
      2 * (10 - Nat.choose (5 - edgeDepth G 5 F e) 3) +
        4 * (if edgeDepth G 5 F e = 3 then 1 else 0) =
        6 + 6 * edgeDepth G 5 F e := by
    intro e he
    have heU : e ∈ familyUnion G 5 F := by rw [h_cov]; exact he
    dsimp [familyUnion] at heU
    simp only [mem_biUnion, mem_univ, true_and] at heU
    obtain ⟨i, hi⟩ := heU
    dsimp [edgeDepth]
    have h_pos : (Finset.univ.filter (fun j : Fin 5 => e ∈ (F j).val)).card ≥ 1 := by
      have : (Finset.univ.filter (fun j : Fin 5 => e ∈ (F j).val)).Nonempty := ⟨i, mem_filter.mpr ⟨mem_univ i, hi⟩⟩
      exact Finset.card_pos.mpr this
    have h_le5 : (Finset.univ.filter (fun j : Fin 5 => e ∈ (F j).val)).card ≤ 5 := by
      have h := card_le_card (subset_univ (Finset.univ.filter (fun j : Fin 5 => e ∈ (F j).val)))
      rw [card_univ, Fintype.card_fin] at h
      exact h
    have h_le3 := edgeDepth_le_three G hC F h_cov e he
    dsimp [edgeDepth] at h_le3
    have hd : (Finset.univ.filter (fun j : Fin 5 => e ∈ (F j).val)).card = 1 ∨
        (Finset.univ.filter (fun j : Fin 5 => e ∈ (F j).val)).card = 2 ∨
        (Finset.univ.filter (fun j : Fin 5 => e ∈ (F j).val)).card = 3 := by omega
    rcases hd with h | h | h <;> simp only [h] <;> decide
  have h_sum_pointwise : (∑ e ∈ G.edgeFinset, (2 * (10 - Nat.choose (5 - edgeDepth G 5 F e) 3) +
      4 * (if edgeDepth G 5 F e = 3 then 1 else 0))) =
      ∑ e ∈ G.edgeFinset, (6 + 6 * edgeDepth G 5 F e) :=
    Finset.sum_congr rfl h_pointwise_2x
  have h_split_lhs : (∑ e ∈ G.edgeFinset, (2 * (10 - Nat.choose (5 - edgeDepth G 5 F e) 3) +
      4 * (if edgeDepth G 5 F e = 3 then 1 else 0))) =
      2 * (∑ e ∈ G.edgeFinset, (10 - Nat.choose (5 - edgeDepth G 5 F e) 3)) +
      4 * (G.edgeFinset.filter (fun e => edgeDepth G 5 F e = 3)).card := by
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    congr 1
    congr 1
    exact (filter_card_eq_sum_ite G.edgeFinset (fun e => edgeDepth G 5 F e = 3)).symm
  have h_split_rhs : (∑ e ∈ G.edgeFinset, (6 + 6 * edgeDepth G 5 F e)) =
      6 * G.edgeFinset.card + 6 * (∑ e ∈ G.edgeFinset, edgeDepth G 5 F e) := by
    rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, mul_comm, Nat.cast_id, ← Finset.mul_sum]
  have hE : 2 * G.edgeFinset.card = 3 * Fintype.card V := cubic_edge_count G hC
  have h_sum_depth := two_mul_sum_edgeDepth_five G F
  have h_rhs_val : 6 * G.edgeFinset.card + 6 * (∑ e ∈ G.edgeFinset, edgeDepth G 5 F e) =
      24 * Fintype.card V := by
    calc 6 * G.edgeFinset.card + 6 * (∑ e ∈ G.edgeFinset, edgeDepth G 5 F e)
      _ = 3 * (2 * G.edgeFinset.card) + 3 * (2 * (∑ e ∈ G.edgeFinset, edgeDepth G 5 F e)) := by ring
      _ = 3 * (3 * Fintype.card V) + 3 * (5 * Fintype.card V) := by rw [hE, h_sum_depth]
      _ = 24 * Fintype.card V := by ring
  have h_main_identity : 2 * (∑ e ∈ G.edgeFinset, (10 - Nat.choose (5 - edgeDepth G 5 F e) 3)) +
      4 * (G.edgeFinset.filter (fun e => edgeDepth G 5 F e = 3)).card = 24 * Fintype.card V := by
    rw [← h_split_lhs, h_sum_pointwise, h_split_rhs, h_rhs_val]
  have h_E3_bound := two_mul_card_depth_three_le_type_R G hC F h_cov
  have h_subfamily_sum : ∑ s ∈ (Finset.univ.powersetCard 3 : Finset (Finset (Fin 5))),
      coveredBy G 3 (subfamilyOfSubset5 G F s) ≥ 12 * (Fintype.card V) - countTypeRVertices G F := by
    rw [h_interchange, h_sum_counts]
    omega
  exact le_trans h_subfamily_sum h_sum_le

/-- Work Package 2B: Five-cover depth formula bound.
    Averaging the 10 three-subfamilies of a 5-cover gives
    15 * n * maxCovered G 3 >= (12 * n - R) * |E(G)|. -/
theorem five_cover_depth_bound_exact (G : SimpleGraph V) [DecidableRel G.Adj]
    (hC : IsCubic G) (F : MatchingFamily G 5)
    (h_cov : familyUnion G 5 F = G.edgeFinset) :
    15 * (Fintype.card V) * maxCovered G 3 ≥ (12 * (Fintype.card V) - countTypeRVertices G F) * G.edgeFinset.card := by
  have hE : 2 * G.edgeFinset.card = 3 * Fintype.card V := cubic_edge_count G hC
  have h_base := five_cover_subfamily_coverage G hC F h_cov
  exact five_cover_depth_arithmetic (Fintype.card V) (countTypeRVertices G F) (maxCovered G 3) G.edgeFinset.card hE h_base

/-- Work Package 2B: Strict improvement over 27/35 when 7*R < 3*n. -/
theorem five_cover_strict_improvement (G : SimpleGraph V) [DecidableRel G.Adj]
    (hC : IsCubic G) (F : MatchingFamily G 5)
    (h_cov : familyUnion G 5 F = G.edgeFinset)
    (h_R : 7 * countTypeRVertices G F < 3 * Fintype.card V)
    (hV : Fintype.card V > 0) :
    35 * (15 * (Fintype.card V) * maxCovered G 3) > 27 * (15 * (Fintype.card V)) * G.edgeFinset.card := by
  have h_bound := five_cover_depth_bound_exact G hC F h_cov
  have h_arith := five_cover_strict_improvement_arithmetic (Fintype.card V) (countTypeRVertices G F) hV h_R
  have hE_pos : G.edgeFinset.card > 0 := by
    have hE : 2 * G.edgeFinset.card = 3 * Fintype.card V := cubic_edge_count G hC
    omega
  nlinarith [h_bound, h_arith]

/-- Work Package 2B: When R = 0, depth-one edges form a perfect matching. -/
theorem five_cover_R_zero_perfect_matching (G : SimpleGraph V) [DecidableRel G.Adj]
    (hC : IsCubic G) (F : MatchingFamily G 5)
    (h_cov : familyUnion G 5 F = G.edgeFinset)
    (hR0 : countTypeRVertices G F = 0) :
    Cubic.Matching.IsPerfectMatchingEdges G (G.edgeFinset.filter (fun e => edgeDepth G 5 F e = 1)) := by
  classical
  constructor
  · exact Finset.filter_subset _ _
  · intro v
    have h_deg : (SimpleGraph.incident G v).card = 3 := hC v
    have h_filt_eq : ((G.edgeFinset.filter (fun e => edgeDepth G 5 F e = 1)).filter (fun e => v ∈ e)) =
        (SimpleGraph.incident G v).filter (fun e => edgeDepth G 5 F e = 1) := by
      ext e; simp only [mem_filter, SimpleGraph.incident]; tauto
    rw [h_filt_eq]
    have h_sum_I : (∑ e ∈ SimpleGraph.incident G v, edgeDepth G 5 F e) = 5 := by
      dsimp [edgeDepth]
      have h_swap : (∑ x ∈ SimpleGraph.incident G v, (Finset.univ.filter (fun i : Fin 5 => x ∈ (F i).val)).card) =
          ∑ i : Fin 5, ((SimpleGraph.incident G v).filter (fun x => x ∈ (F i).val)).card := by
        have h1 : (∑ x ∈ SimpleGraph.incident G v, (Finset.univ.filter (fun i : Fin 5 => x ∈ (F i).val)).card) =
            ∑ x ∈ SimpleGraph.incident G v, ∑ i : Fin 5, (if x ∈ (F i).val then 1 else 0) := by
          apply Finset.sum_congr rfl; intro x _; exact Finset.card_filter _ Finset.univ
        rw [h1, Finset.sum_comm]
        apply Finset.sum_congr rfl; intro i _
        have h2 := (Finset.card_filter (fun x => x ∈ (F i).val) (SimpleGraph.incident G v)).symm
        rw [h2]
      rw [h_swap]
      have h_each_i : ∀ i : Fin 5, ((SimpleGraph.incident G v).filter (fun x => x ∈ (F i).val)).card = 1 := by
        intro i
        have hM := (F i).property.2 v
        have h_sub : (F i).val ⊆ G.edgeFinset := (F i).property.1
        have h_eq : ((SimpleGraph.incident G v).filter (fun x => x ∈ (F i).val)) = ((F i).val.filter (fun x => v ∈ x)) := by
          ext x; simp only [mem_filter, SimpleGraph.incident]; constructor
          · rintro ⟨⟨hxG, hxv⟩, hxF⟩; exact ⟨hxF, hxv⟩
          · rintro ⟨hxF, hxv⟩; exact ⟨⟨h_sub hxF, hxv⟩, hxF⟩
        rw [h_eq, hM]
      have h_sum_ones : (∑ i : Fin 5, ((SimpleGraph.incident G v).filter (fun x => x ∈ (F i).val)).card) = ∑ i : Fin 5, 1 :=
        Finset.sum_congr rfl (fun i _ => h_each_i i)
      rw [h_sum_ones, Finset.sum_const, card_univ, Fintype.card_fin]
      rfl
    have h_not_R : ¬IsTypeRVertex G F v := by
      intro h_is_R
      have h_mem : v ∈ Finset.univ.filter (fun v => IsTypeRVertex G F v) := mem_filter.mpr ⟨mem_univ v, h_is_R⟩
      have h_pos : (Finset.univ.filter (fun v => IsTypeRVertex G F v)).card > 0 := Finset.card_pos.mpr ⟨v, h_mem⟩
      dsimp [countTypeRVertices] at hR0
      omega
    have h_each_ge : ∀ e ∈ SimpleGraph.incident G v, edgeDepth G 5 F e ≥ 1 := by
      intro e he
      have heG : e ∈ G.edgeFinset := (mem_filter.mp he).1
      have heU : e ∈ familyUnion G 5 F := by rw [h_cov]; exact heG
      dsimp [familyUnion] at heU
      simp only [mem_biUnion, mem_univ, true_and] at heU
      obtain ⟨i, hi⟩ := heU
      dsimp [edgeDepth]
      have : (Finset.univ.filter (fun j : Fin 5 => e ∈ (F j).val)).Nonempty := ⟨i, mem_filter.mpr ⟨mem_univ i, hi⟩⟩
      exact Finset.card_pos.mpr this
    have h_count1 : ((SimpleGraph.incident G v).filter (fun e => edgeDepth G 5 F e = 1)).card = 1 := by
      have h_le3 : ∀ e ∈ SimpleGraph.incident G v, edgeDepth G 5 F e ≤ 3 := by
        intro e he
        have h_sum_split : (∑ x ∈ SimpleGraph.incident G v, edgeDepth G 5 F x) =
            edgeDepth G 5 F e + ∑ x ∈ (SimpleGraph.incident G v) \ {e}, edgeDepth G 5 F x := by
          have h_sub : {e} ⊆ SimpleGraph.incident G v := singleton_subset_iff.mpr he
          rw [← Finset.sum_sdiff h_sub, Finset.sum_singleton, add_comm]
        rw [h_sum_split] at h_sum_I
        have h_rem_card : ((SimpleGraph.incident G v) \ {e}).card = 2 := by
          have h_sub : {e} ⊆ SimpleGraph.incident G v := singleton_subset_iff.mpr he
          rw [Finset.card_sdiff, Finset.inter_eq_left.mpr h_sub, h_deg, card_singleton]
        have h_rem_ge : (∑ x ∈ (SimpleGraph.incident G v) \ {e}, edgeDepth G 5 F x) ≥ 2 := by
          have h_each : ∀ x ∈ (SimpleGraph.incident G v) \ {e}, edgeDepth G 5 F x ≥ 1 :=
            fun x hx => h_each_ge x (mem_sdiff.mp hx).1
          have := Finset.sum_le_sum (f := fun _ => 1) (g := fun x => edgeDepth G 5 F x) h_each
          rw [Finset.sum_const, h_rem_card, nsmul_eq_mul, mul_one] at this
          exact this
        omega
      have h_no_3 : ∀ e ∈ SimpleGraph.incident G v, edgeDepth G 5 F e ≠ 3 := by
        intro e1 he1 h3
        apply h_not_R
        have h_rem : ((SimpleGraph.incident G v) \ {e1}).card = 2 := by
          have h_sub : {e1} ⊆ SimpleGraph.incident G v := singleton_subset_iff.mpr he1
          rw [Finset.card_sdiff, Finset.inter_eq_left.mpr h_sub, h_deg, card_singleton]
        obtain ⟨e2, e3, hne, h_eq_rem⟩ := card_eq_two.mp h_rem
        have he2_in : e2 ∈ SimpleGraph.incident G v := (mem_sdiff.mp (by rw [h_eq_rem]; exact mem_insert_self e2 _)).1
        have he3_in : e3 ∈ SimpleGraph.incident G v := (mem_sdiff.mp (by rw [h_eq_rem]; exact mem_insert_of_mem (mem_singleton_self e3))).1
        have hne12 : e1 ≠ e2 := by
          intro h; subst h; have := (mem_sdiff.mp (by rw [h_eq_rem]; exact mem_insert_self e1 _)).2
          exact this (mem_singleton_self e1)
        have hne13 : e1 ≠ e3 := by
          intro h; subst h; have := (mem_sdiff.mp (by rw [h_eq_rem]; exact mem_insert_of_mem (mem_singleton_self e1))).2
          exact this (mem_singleton_self e1)
        have h_sum_all : (∑ x ∈ SimpleGraph.incident G v, edgeDepth G 5 F x) =
            edgeDepth G 5 F e1 + edgeDepth G 5 F e2 + edgeDepth G 5 F e3 := by
          have h_decomp : SimpleGraph.incident G v = {e1} ∪ {e2, e3} := by
            have : SimpleGraph.incident G v = {e1} ∪ ((SimpleGraph.incident G v) \ {e1}) := (union_sdiff_of_subset (singleton_subset_iff.mpr he1)).symm
            rw [this, h_eq_rem]
          rw [h_decomp, sum_union]
          · rw [sum_singleton, sum_pair hne]
            omega
          · rw [disjoint_singleton_left, mem_insert, mem_singleton]
            push Not; exact ⟨hne12, hne13⟩
        rw [h_sum_all, h3] at h_sum_I
        have h2_ge := h_each_ge e2 he2_in
        have h3_ge := h_each_ge e3 he3_in
        have he2_1 : edgeDepth G 5 F e2 = 1 := by omega
        have he3_1 : edgeDepth G 5 F e3 = 1 := by omega
        have h_inc : G.edgeFinset.filter (fun e => v ∈ e) = {e1, e2, e3} := by
          have h_sub : {e1} ⊆ SimpleGraph.incident G v := singleton_subset_iff.mpr he1
          have h_uni : SimpleGraph.incident G v = {e1} ∪ ((SimpleGraph.incident G v) \ {e1}) := (union_sdiff_of_subset h_sub).symm
          have h_inc_eq : SimpleGraph.incident G v = {e1, e2, e3} := by
            rw [h_uni, h_eq_rem]
            rfl
          exact h_inc_eq
        exact ⟨e1, e2, e3, h_inc, hne12, hne, hne13, h3, he2_1, he3_1⟩
      have h_filter_card : ((SimpleGraph.incident G v).filter (fun e => edgeDepth G 5 F e = 1)).card = 1 := by
        have h_part : SimpleGraph.incident G v =
            ((SimpleGraph.incident G v).filter (fun e => edgeDepth G 5 F e = 1)) ∪
            ((SimpleGraph.incident G v).filter (fun e => edgeDepth G 5 F e = 2)) := by
          ext x; simp only [mem_union, mem_filter]; constructor
          · intro hx
            have h_ge := h_each_ge x hx
            have h_le := h_le3 x hx
            have h_ne3 := h_no_3 x hx
            have : edgeDepth G 5 F x = 1 ∨ edgeDepth G 5 F x = 2 := by omega
            rcases this with h1 | h2
            · left; exact ⟨hx, h1⟩
            · right; exact ⟨hx, h2⟩
          · rintro (⟨hx, _⟩ | ⟨hx, _⟩) <;> exact hx
        have h_disj : Disjoint ((SimpleGraph.incident G v).filter (fun e => edgeDepth G 5 F e = 1))
            ((SimpleGraph.incident G v).filter (fun e => edgeDepth G 5 F e = 2)) := by
          rw [disjoint_filter]; intro x _ h1 h2; omega
        have h_sum_filter : (∑ e ∈ SimpleGraph.incident G v, edgeDepth G 5 F e) =
            (∑ e ∈ (SimpleGraph.incident G v).filter (fun e => edgeDepth G 5 F e = 1), 1) +
            (∑ e ∈ (SimpleGraph.incident G v).filter (fun e => edgeDepth G 5 F e = 2), 2) := by
          have h1 : (∑ e ∈ SimpleGraph.incident G v, edgeDepth G 5 F e) =
              (∑ e ∈ (SimpleGraph.incident G v).filter (fun e => edgeDepth G 5 F e = 1), edgeDepth G 5 F e) +
              (∑ e ∈ (SimpleGraph.incident G v).filter (fun e => edgeDepth G 5 F e = 2), edgeDepth G 5 F e) := by
            nth_rw 1 [h_part]
            exact sum_union h_disj
          have h_rw1 : (∑ e ∈ (SimpleGraph.incident G v).filter (fun e => edgeDepth G 5 F e = 1), edgeDepth G 5 F e) =
              ∑ e ∈ (SimpleGraph.incident G v).filter (fun e => edgeDepth G 5 F e = 1), 1 :=
            Finset.sum_congr rfl (fun e he => (mem_filter.mp he).2)
          have h_rw2 : (∑ e ∈ (SimpleGraph.incident G v).filter (fun e => edgeDepth G 5 F e = 2), edgeDepth G 5 F e) =
              ∑ e ∈ (SimpleGraph.incident G v).filter (fun e => edgeDepth G 5 F e = 2), 2 :=
            Finset.sum_congr rfl (fun e he => (mem_filter.mp he).2)
          rw [h1, h_rw1, h_rw2]
        rw [h_sum_I] at h_sum_filter
        have h_c1 : (∑ e ∈ (SimpleGraph.incident G v).filter (fun e => edgeDepth G 5 F e = 1), 1) =
            ((SimpleGraph.incident G v).filter (fun e => edgeDepth G 5 F e = 1)).card := by
          simp
        have h_c2 : (∑ e ∈ (SimpleGraph.incident G v).filter (fun e => edgeDepth G 5 F e = 2), 2) =
            2 * ((SimpleGraph.incident G v).filter (fun e => edgeDepth G 5 F e = 2)).card := by
          simp [mul_comm]
        rw [h_c1, h_c2] at h_sum_filter
        have h_card_sum : ((SimpleGraph.incident G v).filter (fun e => edgeDepth G 5 F e = 1)).card +
            ((SimpleGraph.incident G v).filter (fun e => edgeDepth G 5 F e = 2)).card = 3 := by
          have := card_union_of_disjoint h_disj
          rw [← h_part, h_deg] at this
          exact this.symm
        omega
      exact h_filter_card
    exact h_count1

/-! ### Six-cover uniform depth two: averaging over subfamilies

An edge of depth exactly two in a 6-family is covered by all but
`Nat.choose 4 k` of the `Nat.choose 6 k` k-element subfamilies, because a
subfamily fails to cover it iff it avoids the two matchings containing it.
-/

/-- The k-element subfamily of a 6-family of perfect matchings indexed by a
    k-element index subset of Fin 6. Total in the index set: a default index
    is used when the subset does not have exactly k elements, which never
    happens for subsets of `powersetCard k` below. -/
def subfamilyOfSubset (G : SimpleGraph V) [DecidableRel G.Adj]
    (F : MatchingFamily G 6) (k : ℕ) (s : Finset (Fin 6)) : MatchingFamily G k :=
  fun i => if h : s.card = k then F ↑(s.orderIsoOfFin h i) else F ⟨0, by omega⟩

/-- An edge is covered by the subfamily family of `s` iff some matching indexed
    by `s` contains it. -/
lemma mem_familyUnion_subfamilyOfSubset (G : SimpleGraph V) [DecidableRel G.Adj]
    (F : MatchingFamily G 6) (k : ℕ) (s : Finset (Fin 6)) (hs : s.card = k)
    (e : Sym2 V) :
    e ∈ familyUnion G k (subfamilyOfSubset G F k s) ↔ ∃ i ∈ s, e ∈ (F i).val := by
  have h_eq : subfamilyOfSubset G F k s = fun i => F ↑(s.orderIsoOfFin hs i) := by
    funext i
    simp only [subfamilyOfSubset, dite_eq_left hs]
  simp only [familyUnion, mem_biUnion, mem_univ, true_and, h_eq]
  constructor
  · rintro ⟨j, hj⟩
    exact ⟨↑(s.orderIsoOfFin hs j), (s.orderIsoOfFin hs j).2, hj⟩
  · rintro ⟨i, hi, hei⟩
    refine ⟨(s.orderIsoOfFin hs).symm ⟨i, hi⟩, ?_⟩
    have h_symm : s.orderIsoOfFin hs ((s.orderIsoOfFin hs).symm ⟨i, hi⟩) = ⟨i, hi⟩ :=
      (s.orderIsoOfFin hs).apply_symm_apply ⟨i, hi⟩
    simp only [h_symm]
    exact hei

/-- Coverage count of a family as a sum of edge indicators. -/
lemma coveredBy_eq_sum_indicator (G : SimpleGraph V) [DecidableRel G.Adj] (k : ℕ)
    (T : MatchingFamily G k) :
    coveredBy G k T = ∑ e ∈ G.edgeFinset, (if e ∈ familyUnion G k T then (1:ℕ) else 0) := by
  classical
  have h_sub : familyUnion G k T ⊆ G.edgeFinset := by
    intro e he
    simp only [familyUnion, mem_biUnion, mem_univ, true_and] at he
    obtain ⟨i, hi⟩ := he
    exact (T i).property.1 hi
  have h_eq : G.edgeFinset.filter (fun e => e ∈ familyUnion G k T) = familyUnion G k T := by
    ext e
    simp only [mem_filter]
    constructor
    · rintro ⟨_, he⟩; exact he
    · intro he; exact ⟨h_sub he, he⟩
  calc coveredBy G k T = (G.edgeFinset.filter (fun e => e ∈ familyUnion G k T)).card := by
        rw [h_eq]
        rfl
    _ = ∑ e ∈ G.edgeFinset, (if e ∈ familyUnion G k T then (1:ℕ) else 0) :=
        filter_card_eq_sum_ite G.edgeFinset (fun e => e ∈ familyUnion G k T)

/-- Key count for the six-cover averaging: an edge of depth exactly two in a
    6-family is covered by exactly `Nat.choose 6 k - Nat.choose 4 k` of the
    k-element subfamilies. -/
lemma six_cover_covered_count (G : SimpleGraph V) [DecidableRel G.Adj]
    (F : MatchingFamily G 6) (h_d2 : ∀ e ∈ G.edgeFinset, edgeDepth G 6 F e = 2)
    (k : ℕ) (e : Sym2 V) (he : e ∈ G.edgeFinset) :
    ((Finset.univ.powersetCard k : Finset (Finset (Fin 6))).filter
      (fun s => e ∈ familyUnion G k (subfamilyOfSubset G F k s))).card =
      Nat.choose 6 k - Nat.choose 4 k := by
  classical
  set Se : Finset (Fin 6) := Finset.univ.filter (fun i => e ∈ (F i).val) with hSe_def
  have hSe_card : Se.card = 2 := h_d2 e he
  have h_univ : (Finset.univ : Finset (Fin 6)).card = 6 := by simp
  have h_comp_card : (Finset.univ \ Se).card = 4 := by
    rw [Finset.card_sdiff, Finset.inter_univ, h_univ, hSe_card]
  -- Split the subfamilies into covering and non-covering ones.
  have h_split :
      ((Finset.univ.powersetCard k : Finset (Finset (Fin 6))).filter
        (fun s => e ∈ familyUnion G k (subfamilyOfSubset G F k s))).card +
      ((Finset.univ.powersetCard k : Finset (Finset (Fin 6))).filter
        (fun s => ¬ e ∈ familyUnion G k (subfamilyOfSubset G F k s))).card
      = (Finset.univ.powersetCard k : Finset (Finset (Fin 6))).card := by
    have h_u : (Finset.univ.powersetCard k : Finset (Finset (Fin 6))).filter
        (fun s => e ∈ familyUnion G k (subfamilyOfSubset G F k s)) ∪
        (Finset.univ.powersetCard k : Finset (Finset (Fin 6))).filter
        (fun s => ¬ e ∈ familyUnion G k (subfamilyOfSubset G F k s))
        = Finset.univ.powersetCard k := by
      ext s
      simp only [mem_union, mem_filter]
      by_cases hs : e ∈ familyUnion G k (subfamilyOfSubset G F k s) <;> simp [hs]
    have h_d : Disjoint
        ((Finset.univ.powersetCard k : Finset (Finset (Fin 6))).filter
          (fun s => e ∈ familyUnion G k (subfamilyOfSubset G F k s)))
        ((Finset.univ.powersetCard k : Finset (Finset (Fin 6))).filter
          (fun s => ¬ e ∈ familyUnion G k (subfamilyOfSubset G F k s))) := by
      rw [Finset.disjoint_right]
      intro a ha
      simp only [mem_filter] at ha ⊢
      tauto
    have h_card : ((Finset.univ.powersetCard k : Finset (Finset (Fin 6))).filter
        (fun s => e ∈ familyUnion G k (subfamilyOfSubset G F k s)) ∪
        (Finset.univ.powersetCard k : Finset (Finset (Fin 6))).filter
        (fun s => ¬ e ∈ familyUnion G k (subfamilyOfSubset G F k s))).card
        = ((Finset.univ.powersetCard k : Finset (Finset (Fin 6))).filter
            (fun s => e ∈ familyUnion G k (subfamilyOfSubset G F k s))).card +
          ((Finset.univ.powersetCard k : Finset (Finset (Fin 6))).filter
            (fun s => ¬ e ∈ familyUnion G k (subfamilyOfSubset G F k s))).card :=
      Finset.card_union_of_disjoint h_d
    rw [h_u] at h_card
    exact h_card.symm
  -- A subfamily avoids the edge iff its index set avoids the two matchings
  -- containing the edge.
  have h_avoid_mem : ∀ s : Finset (Fin 6),
      (s ∈ (Finset.univ.powersetCard k : Finset (Finset (Fin 6))).filter
        (fun s => ¬ e ∈ familyUnion G k (subfamilyOfSubset G F k s)) ↔
       s ∈ (Finset.univ \ Se).powersetCard k) := by
    intro s
    by_cases hs : s.card = k
    · have hcov := mem_familyUnion_subfamilyOfSubset G F k s hs e
      simp only [mem_filter, Finset.mem_powersetCard, hcov, hSe_def]
      constructor
      · rintro ⟨⟨_, _⟩, hall⟩
        refine ⟨?_, hs⟩
        intro i hi
        have hne : e ∉ (F i).val := fun hc => hall ⟨i, hi, hc⟩
        simp only [Finset.mem_sdiff, mem_univ, true_and, Finset.mem_filter]
        exact hne
      · rintro ⟨hsub, _⟩
        refine ⟨⟨Finset.subset_univ s, hs⟩, ?_⟩
        intro h
        obtain ⟨i, hi, hfi⟩ := h
        have hmem : i ∈ Finset.univ \ Se := hsub hi
        simp only [Finset.mem_sdiff, mem_univ, true_and, hSe_def,
          Finset.mem_filter] at hmem
        exact hmem hfi
    · constructor
      · intro h
        have hcard := (Finset.mem_powersetCard.mp (Finset.mem_filter.mp h).1).2
        exact (hs hcard).elim
      · intro h
        have hcard := (Finset.mem_powersetCard.mp h).2
        exact (hs hcard).elim
  have h_avoid_eq :
      ((Finset.univ.powersetCard k : Finset (Finset (Fin 6))).filter
        (fun s => ¬ e ∈ familyUnion G k (subfamilyOfSubset G F k s)))
      = (Finset.univ \ Se).powersetCard k := Finset.ext h_avoid_mem
  have h_avoid_card :
      ((Finset.univ.powersetCard k : Finset (Finset (Fin 6))).filter
        (fun s => ¬ e ∈ familyUnion G k (subfamilyOfSubset G F k s))).card
      = Nat.choose 4 k := by
    rw [h_avoid_eq, Finset.card_powersetCard, h_comp_card]
  have h_total : (Finset.univ.powersetCard k : Finset (Finset (Fin 6))).card
      = Nat.choose 6 k := by
    rw [Finset.card_powersetCard, h_univ]
  omega

/-- Double counting the total coverage of all k-element subfamilies of a
    uniform depth-two 6-family. -/
lemma six_cover_subfamily_sum (G : SimpleGraph V) [DecidableRel G.Adj]
    (F : MatchingFamily G 6) (h_d2 : ∀ e ∈ G.edgeFinset, edgeDepth G 6 F e = 2) (k : ℕ) :
    ∑ s ∈ Finset.univ.powersetCard k,
      coveredBy G k (subfamilyOfSubset G F k s) =
    (Nat.choose 6 k - Nat.choose 4 k) * G.edgeFinset.card := by
  classical
  have h_cov : ∀ s ∈ (Finset.univ.powersetCard k : Finset (Finset (Fin 6))),
      coveredBy G k (subfamilyOfSubset G F k s) =
      ∑ e ∈ G.edgeFinset,
        (if e ∈ familyUnion G k (subfamilyOfSubset G F k s) then (1:ℕ) else 0) :=
    fun s _ => coveredBy_eq_sum_indicator G k _
  rw [Finset.sum_congr rfl h_cov, Finset.sum_comm]
  have h_inner : ∀ e ∈ G.edgeFinset,
      (∑ s ∈ Finset.univ.powersetCard k,
        (if e ∈ familyUnion G k (subfamilyOfSubset G F k s) then (1:ℕ) else 0))
      = Nat.choose 6 k - Nat.choose 4 k := by
    intro e he
    have h1 := six_cover_covered_count G F h_d2 k e he
    rw [← filter_card_eq_sum_ite (Finset.univ.powersetCard k)
      (fun s => e ∈ familyUnion G k (subfamilyOfSubset G F k s))]
    exact h1
  rw [Finset.sum_congr rfl h_inner]
  have h_final : ∑ e ∈ G.edgeFinset, (Nat.choose 6 k - Nat.choose 4 k)
      = (Nat.choose 6 k - Nat.choose 4 k) * G.edgeFinset.card := by
    rw [Finset.sum_const, nsmul_eq_mul, mul_comm, Nat.cast_id]
  rw [h_final]

/-- Averaging the 20 three-subfamilies of a uniform depth-two 6-cover gives
    20 * maxCovered G 3 >= 16 * |E(G)|. -/
theorem six_cover_three_subfamily_coverage (G : SimpleGraph V) [DecidableRel G.Adj]
    (F : MatchingFamily G 6)
    (h_d2 : ∀ e ∈ G.edgeFinset, edgeDepth G 6 F e = 2) :
    20 * maxCovered G 3 ≥ 16 * G.edgeFinset.card := by
  classical
  have h_sum := six_cover_subfamily_sum G F h_d2 3
  have h_card : (Finset.univ.powersetCard 3 : Finset (Finset (Fin 6))).card = 20 := by
    rw [Finset.card_powersetCard]
    norm_num
    decide
  have h_le : ∑ s ∈ (Finset.univ.powersetCard 3 : Finset (Finset (Fin 6))),
      coveredBy G 3 (subfamilyOfSubset G F 3 s) ≤ 20 * maxCovered G 3 := by
    have h_step : (∑ s ∈ (Finset.univ.powersetCard 3 : Finset (Finset (Fin 6))),
        coveredBy G 3 (subfamilyOfSubset G F 3 s)) ≤
        ∑ _s ∈ (Finset.univ.powersetCard 3 : Finset (Finset (Fin 6))), maxCovered G 3 :=
      Finset.sum_le_sum
        (fun (s : Finset (Fin 6))
          (_ : s ∈ (Finset.univ.powersetCard 3 : Finset (Finset (Fin 6)))) =>
          coveredBy_le_maxCovered G 3 (subfamilyOfSubset G F 3 s))
    have h_const : ∑ _s ∈ (Finset.univ.powersetCard 3 : Finset (Finset (Fin 6))),
        maxCovered G 3
        = (Finset.univ.powersetCard 3 : Finset (Finset (Fin 6))).card * maxCovered G 3 := by
      rw [Finset.sum_const, nsmul_eq_mul, Nat.cast_id]
    have h1 := h_step.trans (le_of_eq h_const)
    rw [h_card] at h1
    exact h1
  have h_choose63 : Nat.choose 6 3 = 20 := by decide
  have h_choose43 : Nat.choose 4 3 = 4 := by decide
  rw [h_choose63, h_choose43] at h_sum
  omega

/-- Work Package 2B: Six-cover uniform depth two bound for 3 matchings: 5 * m3 >= 4 * |E|. -/
theorem six_cover_uniform_depth_two_three_matchings (G : SimpleGraph V) [DecidableRel G.Adj]
    (F : MatchingFamily G 6)
    (h_d2 : ∀ e ∈ G.edgeFinset, edgeDepth G 6 F e = 2) :
    5 * maxCovered G 3 ≥ 4 * G.edgeFinset.card := by
  have h_base := six_cover_three_subfamily_coverage G F h_d2
  exact six_cover_uniform_depth_two_three_matchings_arithmetic (maxCovered G 3) G.edgeFinset.card h_base

/-- Averaging the 15 four-subfamilies of a uniform depth-two 6-cover gives
    15 * maxCovered G 4 >= 14 * |E(G)|. -/
theorem six_cover_four_subfamily_coverage (G : SimpleGraph V) [DecidableRel G.Adj]
    (F : MatchingFamily G 6)
    (h_d2 : ∀ e ∈ G.edgeFinset, edgeDepth G 6 F e = 2) :
    15 * maxCovered G 4 ≥ 14 * G.edgeFinset.card := by
  classical
  have h_sum := six_cover_subfamily_sum G F h_d2 4
  have h_card : (Finset.univ.powersetCard 4 : Finset (Finset (Fin 6))).card = 15 := by
    rw [Finset.card_powersetCard]
    norm_num
    decide
  have h_le : ∑ s ∈ (Finset.univ.powersetCard 4 : Finset (Finset (Fin 6))),
      coveredBy G 4 (subfamilyOfSubset G F 4 s) ≤ 15 * maxCovered G 4 := by
    have h_step : (∑ s ∈ (Finset.univ.powersetCard 4 : Finset (Finset (Fin 6))),
        coveredBy G 4 (subfamilyOfSubset G F 4 s)) ≤
        ∑ _s ∈ (Finset.univ.powersetCard 4 : Finset (Finset (Fin 6))), maxCovered G 4 :=
      Finset.sum_le_sum
        (fun (s : Finset (Fin 6))
          (_ : s ∈ (Finset.univ.powersetCard 4 : Finset (Finset (Fin 6)))) =>
          coveredBy_le_maxCovered G 4 (subfamilyOfSubset G F 4 s))
    have h_const : ∑ _s ∈ (Finset.univ.powersetCard 4 : Finset (Finset (Fin 6))),
        maxCovered G 4
        = (Finset.univ.powersetCard 4 : Finset (Finset (Fin 6))).card * maxCovered G 4 := by
      rw [Finset.sum_const, nsmul_eq_mul, Nat.cast_id]
    have h1 := h_step.trans (le_of_eq h_const)
    rw [h_card] at h1
    exact h1
  have h_choose64 : Nat.choose 6 4 = 15 := by decide
  have h_choose44 : Nat.choose 4 4 = 1 := by decide
  rw [h_choose64, h_choose44] at h_sum
  omega

/-- Work Package 2B: Six-cover uniform depth two bound for 4 matchings: 15 * m4 >= 14 * |E|. -/
theorem six_cover_uniform_depth_two_four_matchings (G : SimpleGraph V) [DecidableRel G.Adj]
    (F : MatchingFamily G 6)
    (h_d2 : ∀ e ∈ G.edgeFinset, edgeDepth G 6 F e = 2) :
    15 * maxCovered G 4 ≥ 14 * G.edgeFinset.card := by
  have h_base := six_cover_four_subfamily_coverage G F h_d2
  exact six_cover_uniform_depth_two_four_matchings_arithmetic (maxCovered G 4) G.edgeFinset.card h_base

/-! ### Five-cover replacement criterion (prop:fivecoverreplacement)

`U_i`, `D_i`, `C_i` are the three edge classes of the TeX proposition, and the
replacement of `M_i` by a perfect matching `N` containing `U_i` is expressed by
`Function.update F i N`. -/

/-- Sum of incident edge depths for an arbitrary matching family: each of the
`k` matchings contributes exactly one incident edge at `v`. -/
lemma incident_sum_edgeDepth_of_family (G : SimpleGraph V) [DecidableRel G.Adj]
    (k : ℕ) (F : MatchingFamily G k) (v : V) :
    (∑ e ∈ SimpleGraph.incident G v, edgeDepth G k F e) = k := by
  dsimp [edgeDepth]
  have h_swap : (∑ x ∈ SimpleGraph.incident G v, (Finset.univ.filter (fun i : Fin k => x ∈ (F i).val)).card) =
      ∑ i : Fin k, ((SimpleGraph.incident G v).filter (fun x => x ∈ (F i).val)).card := by
    have h1 : (∑ x ∈ SimpleGraph.incident G v, (Finset.univ.filter (fun i : Fin k => x ∈ (F i).val)).card) =
        ∑ x ∈ SimpleGraph.incident G v, ∑ i : Fin k, (if x ∈ (F i).val then 1 else 0) := by
      apply Finset.sum_congr rfl; intro x _; exact Finset.card_filter _ Finset.univ
    rw [h1, Finset.sum_comm]
    apply Finset.sum_congr rfl; intro i _
    have h2 := (Finset.card_filter (fun x => x ∈ (F i).val) (SimpleGraph.incident G v)).symm
    rw [h2]
  rw [h_swap]
  have h_each_i : ∀ i : Fin k, ((SimpleGraph.incident G v).filter (fun x => x ∈ (F i).val)).card = 1 := by
    intro i
    have hM := (F i).property.2 v
    have h_sub : (F i).val ⊆ G.edgeFinset := (F i).property.1
    have h_eq : ((SimpleGraph.incident G v).filter (fun x => x ∈ (F i).val)) = ((F i).val.filter (fun x => v ∈ x)) := by
      ext x; simp only [mem_filter, SimpleGraph.incident]; constructor
      · rintro ⟨⟨hxG, hxv⟩, hxF⟩; exact ⟨hxF, hxv⟩
      · rintro ⟨hxF, hxv⟩; exact ⟨⟨h_sub hxF, hxv⟩, hxF⟩
    rw [h_eq, hM]
  have h_sum_ones : (∑ i : Fin k, ((SimpleGraph.incident G v).filter (fun x => x ∈ (F i).val)).card) = ∑ i : Fin k, 1 :=
    Finset.sum_congr rfl (fun i _ => h_each_i i)
  rw [h_sum_ones, Finset.sum_const, card_univ, Fintype.card_fin]
  simp

/-- In a four-cover of a cubic graph no edge lies in three of the matchings:
at each vertex the four incidences split as `(2,1,1)` among the three incident
edges. -/
lemma edgeDepth_le_two_of_four_cover (G : SimpleGraph V) [DecidableRel G.Adj]
    (hC : IsCubic G) (F : MatchingFamily G 4)
    (h_cov : familyUnion G 4 F = G.edgeFinset)
    (e : Sym2 V) : edgeDepth G 4 F e ≤ 2 := by
  classical
  by_cases he : e ∈ G.edgeFinset
  · obtain ⟨u, _w, huv⟩ := sym2_exists e
    have he_in : e ∈ SimpleGraph.incident G u := by
      rw [SimpleGraph.incident, mem_filter]
      refine ⟨he, ?_⟩
      rw [huv]
      simp only [Sym2.mem_iff, true_or]
    have h_deg : (SimpleGraph.incident G u).card = 3 := hC u
    have h_sum := incident_sum_edgeDepth_of_family G 4 F u
    have h_each_ge : ∀ x ∈ SimpleGraph.incident G u, edgeDepth G 4 F x ≥ 1 := by
      intro x hx
      have hxG : x ∈ G.edgeFinset := (mem_filter.mp hx).1
      have hxU : x ∈ familyUnion G 4 F := by rw [h_cov]; exact hxG
      simp only [familyUnion, mem_biUnion, mem_univ, true_and] at hxU
      obtain ⟨i, hi⟩ := hxU
      dsimp [edgeDepth]
      have : (Finset.univ.filter (fun j : Fin 4 => x ∈ (F j).val)).Nonempty :=
        ⟨i, mem_filter.mpr ⟨mem_univ i, hi⟩⟩
      exact Finset.card_pos.mpr this
    have h_e_ge : edgeDepth G 4 F e ≥ 1 := h_each_ge e he_in
    have h_card_removed : ((SimpleGraph.incident G u) \ {e}).card = 2 := by
      have h_sub : ({e} : Finset (Sym2 V)) ⊆ SimpleGraph.incident G u := singleton_subset_iff.mpr he_in
      rw [Finset.card_sdiff, Finset.inter_eq_left.mpr h_sub, h_deg, card_singleton]
    have h_rem_ge : (∑ x ∈ (SimpleGraph.incident G u) \ {e}, edgeDepth G 4 F x) ≥ 2 := by
      have h_each : ∀ x ∈ (SimpleGraph.incident G u) \ {e}, edgeDepth G 4 F x ≥ 1 :=
        fun x hx => h_each_ge x (mem_sdiff.mp hx).1
      have h_le := Finset.sum_le_sum (f := fun _ => 1) (g := fun x => edgeDepth G 4 F x) h_each
      rw [Finset.sum_const, h_card_removed, nsmul_eq_mul, mul_one] at h_le
      exact h_le
    have h_split : (∑ x ∈ SimpleGraph.incident G u, edgeDepth G 4 F x) =
        edgeDepth G 4 F e + (∑ x ∈ (SimpleGraph.incident G u) \ {e}, edgeDepth G 4 F x) := by
      have h_sub : {e} ⊆ SimpleGraph.incident G u := singleton_subset_iff.mpr he_in
      rw [← Finset.sum_sdiff h_sub, Finset.sum_singleton, add_comm]
    rw [h_split] at h_sum
    omega
  · dsimp [edgeDepth]
    have h_empty : (Finset.univ.filter (fun j : Fin 4 => e ∈ (F j).val)) = ∅ := by
      ext j
      simp only [mem_filter, mem_univ, true_and, Finset.notMem_empty]
      exact ⟨fun h => he ((F j).property.1 h), fun h => False.elim h⟩
    rw [h_empty]
    simp

/-- `U_i`: edges covered only by `M_i` in the five-cover. -/
def fiveCoverUnique (G : SimpleGraph V) [DecidableRel G.Adj]
    (F : MatchingFamily G 5) (i : Fin 5) : Finset (Sym2 V) :=
  G.edgeFinset.filter (fun e => edgeDepth G 5 F e = 1 ∧ e ∈ (F i).val)

/-- `D_i`: triply covered edges lying in `M_i`. -/
def fiveCoverDeepIn (G : SimpleGraph V) [DecidableRel G.Adj]
    (F : MatchingFamily G 5) (i : Fin 5) : Finset (Sym2 V) :=
  G.edgeFinset.filter (fun e => edgeDepth G 5 F e = 3 ∧ e ∈ (F i).val)

/-- `C_i`: doubly covered edges not lying in `M_i`. -/
def fiveCoverPairOut (G : SimpleGraph V) [DecidableRel G.Adj]
    (F : MatchingFamily G 5) (i : Fin 5) : Finset (Sym2 V) :=
  G.edgeFinset.filter (fun e => edgeDepth G 5 F e = 2 ∧ e ∉ (F i).val)

/-- Depth bookkeeping for the replacement `M_i := N`: the updated depth plus
the old `M_i`-indicator equals the old depth plus the `N`-indicator. -/
lemma edgeDepth_update_add (G : SimpleGraph V) [DecidableRel G.Adj]
    (F : MatchingFamily G 5) (i : Fin 5) (N : Cubic.Matching.PerfectMatchingEdges G) (e : Sym2 V) :
    edgeDepth G 5 (Function.update F i N) e + (if e ∈ (F i).val then (1:ℕ) else 0) =
      edgeDepth G 5 F e + (if e ∈ N.val then 1 else 0) := by
  classical
  dsimp [edgeDepth]
  have h_i : (if e ∈ (F i).val then (1:ℕ) else 0) =
      ∑ j : Fin 5, (if j = i then (if e ∈ (F i).val then 1 else 0) else 0) := by
    simp
  have h_n : (if e ∈ N.val then (1:ℕ) else 0) =
      ∑ j : Fin 5, (if j = i then (if e ∈ N.val then 1 else 0) else 0) := by
    simp
  rw [h_i, h_n]
  have h_card : ∀ (φ : Fin 5 → Cubic.Matching.PerfectMatchingEdges G),
      (Finset.univ.filter (fun j : Fin 5 => e ∈ (φ j).val)).card =
        ∑ j : Fin 5, (if e ∈ (φ j).val then 1 else 0) := fun φ =>
    filter_card_eq_sum_ite Finset.univ (fun j => e ∈ (φ j).val)
  rw [h_card (Function.update F i N), h_card F, ← Finset.sum_add_distrib,
    ← Finset.sum_add_distrib]
  have h_pt : ∀ j : Fin 5,
      ((if e ∈ (Function.update F i N j).val then (1:ℕ) else 0) +
          (if j = i then (if e ∈ (F i).val then 1 else 0) else 0)) =
      ((if e ∈ (F j).val then 1 else 0) +
          (if j = i then (if e ∈ N.val then 1 else 0) else 0)) := by
    intro j
    by_cases hji : j = i
    · subst hji
      rw [Function.update_self]
      split_ifs <;> omega
    · rw [Function.update_of_ne hji N F]
      simp only [ite_eq_right hji]
  exact Finset.sum_congr rfl (fun j _ => h_pt j)

/-- Replacing `M_i` by a perfect matching `N` containing `U_i` again gives a
five-cover. -/
lemma familyUnion_update_of_unique_subset (G : SimpleGraph V) [DecidableRel G.Adj]
    (F : MatchingFamily G 5) (h_cov : familyUnion G 5 F = G.edgeFinset)
    (i : Fin 5) (N : Cubic.Matching.PerfectMatchingEdges G) (hN : fiveCoverUnique G F i ⊆ N.val) :
    familyUnion G 5 (Function.update F i N) = G.edgeFinset := by
  classical
  have h_sub : familyUnion G 5 (Function.update F i N) ⊆ G.edgeFinset := by
    intro e hmem
    simp only [familyUnion, mem_biUnion, mem_univ, true_and] at hmem
    obtain ⟨j, hj⟩ := hmem
    by_cases hji : j = i
    · rw [hji, Function.update_self] at hj
      exact N.property.1 hj
    · rw [Function.update_of_ne hji N F] at hj
      exact (F j).property.1 hj
  apply Finset.ext
  intro e
  refine ⟨fun hmem => h_sub hmem, fun he => ?_⟩
  have heU : e ∈ familyUnion G 5 F := by rw [h_cov]; exact he
  simp only [familyUnion, mem_biUnion, mem_univ, true_and] at heU
  obtain ⟨j, hj⟩ := heU
  by_cases honly : ∀ j' : Fin 5, e ∈ (F j').val → j' = i
  · have hji : j = i := honly j hj
    rw [hji] at hj
    have h_sing : (Finset.univ.filter (fun j' : Fin 5 => e ∈ (F j').val)) = {i} := by
      ext j'
      simp only [mem_filter, mem_univ, true_and, mem_singleton]
      exact ⟨fun h => honly j' h, fun h => by rw [h]; exact hj⟩
    have hdepth1 : edgeDepth G 5 F e = 1 ∧ e ∈ (F i).val := by
      dsimp [edgeDepth]
      refine ⟨?_, hj⟩
      rw [h_sing, card_singleton]
    have hU : e ∈ fiveCoverUnique G F i := mem_filter.mpr ⟨he, hdepth1⟩
    exact Finset.mem_biUnion.mpr ⟨i, mem_univ i,
      by rw [Function.update_self]; exact hN hU⟩
  · simp only [not_forall] at honly
    obtain ⟨j', hj'mem, hj'ne⟩ := honly
    exact Finset.mem_biUnion.mpr ⟨j', mem_univ j',
      by rw [Function.update_of_ne hj'ne N F]; exact hj'mem⟩

/-- Congruence for numeric indicators of decidable propositions. -/
lemma ite_congr_prop {P Q : Prop} [Decidable P] [Decidable Q] (X : Nat) (h : P ↔ Q) :
    (if P then (X:Nat) else 0) = (if Q then X else 0) := by
  by_cases hP : P
  · rw [ite_eq_left hP, ite_eq_left (h.mp hP)]
  · rw [ite_eq_right hP, ite_eq_right (fun hQ => hP (h.mpr hQ))]

/-- Pointwise depth bookkeeping for the replacement identity: the updated depth
is the old depth corrected by the two membership indicators, and all depths are
bounded by three (the replacement is again a cover of a cubic graph), so an
edge changes its triple-coverage status exactly in the classes `D_i` and
`C_i`. -/
lemma replacement_pointwise (G : SimpleGraph V) [DecidableRel G.Adj]
    (hC : IsCubic G) (F : MatchingFamily G 5)
    (h_cov : familyUnion G 5 F = G.edgeFinset)
    (i : Fin 5) (N : Cubic.Matching.PerfectMatchingEdges G) (hN : fiveCoverUnique G F i ⊆ N.val)
    (e : Sym2 V) (he : e ∈ G.edgeFinset) :
    (if edgeDepth G 5 (Function.update F i N) e = 3 then (1:Nat) else 0) +
        (if edgeDepth G 5 F e = 3 ∧ e ∈ (F i).val then 1 else 0) =
      (if edgeDepth G 5 F e = 3 then 1 else 0) +
        (if e ∈ N.val ∧ e ∈ fiveCoverDeepIn G F i ∪ fiveCoverPairOut G F i then 1 else 0) := by
  classical
  have h_cov' : familyUnion G 5 (Function.update F i N) = G.edgeFinset :=
    familyUnion_update_of_unique_subset G F h_cov i N hN
  have hd3 : edgeDepth G 5 F e ≤ 3 := edgeDepth_le_three G hC F h_cov e he
  have hd3' : edgeDepth G 5 (Function.update F i N) e ≤ 3 :=
    edgeDepth_le_three G hC (Function.update F i N) h_cov' e he
  have hrel := edgeDepth_update_add G F i N e
  have hD_mem : e ∈ fiveCoverDeepIn G F i ↔
      (edgeDepth G 5 F e = 3 ∧ e ∈ (F i).val) :=
    ⟨fun h => (mem_filter.mp h).2, fun h => mem_filter.mpr ⟨he, h⟩⟩
  have hC_mem : e ∈ fiveCoverPairOut G F i ↔
      (edgeDepth G 5 F e = 2 ∧ e ∉ (F i).val) :=
    ⟨fun h => (mem_filter.mp h).2, fun h => mem_filter.mpr ⟨he, h⟩⟩
  have hDC_mem : e ∈ fiveCoverDeepIn G F i ∪ fiveCoverPairOut G F i ↔
      ((edgeDepth G 5 F e = 3 ∧ e ∈ (F i).val) ∨
        (edgeDepth G 5 F e = 2 ∧ e ∉ (F i).val)) := by
    rw [mem_union, hD_mem, hC_mem]
  by_cases hm : e ∈ (F i).val
  · by_cases hn : e ∈ N.val
    · rw [ite_eq_left hm, ite_eq_left hn] at hrel
      have h1 : (if edgeDepth G 5 F e = 3 ∧ e ∈ (F i).val then (1:Nat) else 0) =
          (if edgeDepth G 5 F e = 3 then 1 else 0) :=
        ite_congr_prop (X := 1) (by simp [hm])
      have h2 : (if e ∈ N.val ∧ e ∈ fiveCoverDeepIn G F i ∪
            fiveCoverPairOut G F i then (1:Nat) else 0) =
          (if e ∈ fiveCoverDeepIn G F i ∪ fiveCoverPairOut G F i then (1:Nat) else 0) :=
        ite_congr_prop (X := 1) (by simp [hn])
      have h3 : (if e ∈ fiveCoverDeepIn G F i ∪ fiveCoverPairOut G F i
            then (1:Nat) else 0) =
          (if edgeDepth G 5 F e = 3 then 1 else 0) :=
        ite_congr_prop (X := 1) (by rw [hDC_mem]; simp [hm])
      rw [h1, h2, h3]
      split_ifs <;> omega
    · rw [ite_eq_left hm, ite_eq_right hn] at hrel
      have h1 : (if edgeDepth G 5 F e = 3 ∧ e ∈ (F i).val then (1:Nat) else 0) =
          (if edgeDepth G 5 F e = 3 then 1 else 0) :=
        ite_congr_prop (X := 1) (by simp [hm])
      have h2 : (if e ∈ N.val ∧ e ∈ fiveCoverDeepIn G F i ∪
            fiveCoverPairOut G F i then (1:Nat) else 0) =
          (if False then (1:Nat) else 0) :=
        ite_congr_prop (X := 1) (by simp [hn])
      rw [h1, h2]
      have hf : (if False then (1:Nat) else 0) = (0:Nat) := rfl
      rw [hf]
      split_ifs <;> omega
  · by_cases hn : e ∈ N.val
    · rw [ite_eq_right hm, ite_eq_left hn] at hrel
      have h1 : (if edgeDepth G 5 F e = 3 ∧ e ∈ (F i).val then (1:Nat) else 0) =
          (if False then (1:Nat) else 0) :=
        ite_congr_prop (X := 1) (by simp [hm])
      have h2 : (if e ∈ N.val ∧ e ∈ fiveCoverDeepIn G F i ∪
            fiveCoverPairOut G F i then (1:Nat) else 0) =
          (if e ∈ fiveCoverDeepIn G F i ∪ fiveCoverPairOut G F i then (1:Nat) else 0) :=
        ite_congr_prop (X := 1) (by simp [hn])
      have h3 : (if e ∈ fiveCoverDeepIn G F i ∪ fiveCoverPairOut G F i
            then (1:Nat) else 0) =
          (if edgeDepth G 5 F e = 2 then 1 else 0) :=
        ite_congr_prop (X := 1) (by rw [hDC_mem]; simp [hm])
      rw [h1, h2, h3]
      have hf : (if False then (1:Nat) else 0) = (0:Nat) := rfl
      rw [hf]
      split_ifs <;> omega
    · rw [ite_eq_right hm, ite_eq_right hn] at hrel
      have h1 : (if edgeDepth G 5 F e = 3 ∧ e ∈ (F i).val then (1:Nat) else 0) =
          (if False then (1:Nat) else 0) :=
        ite_congr_prop (X := 1) (by simp [hm])
      have h2 : (if e ∈ N.val ∧ e ∈ fiveCoverDeepIn G F i ∪
            fiveCoverPairOut G F i then (1:Nat) else 0) =
          (if False then (1:Nat) else 0) :=
        ite_congr_prop (X := 1) (by simp [hn])
      rw [h1, h2]
      have hf : (if False then (1:Nat) else 0) = (0:Nat) := rfl
      rw [hf]
      split_ifs <;> omega

/-- `prop:fivecoverreplacement`, identity (R5) in subtraction-free
natural-number form: replacing `M_i` by `N ⊇ U_i` changes the number of
triply covered edges by `-|D_i| + |N ∩ (D_i ∪ C_i)|`. -/
theorem five_cover_replacement_identity (G : SimpleGraph V) [DecidableRel G.Adj]
    (hC : IsCubic G) (F : MatchingFamily G 5)
    (h_cov : familyUnion G 5 F = G.edgeFinset)
    (i : Fin 5) (N : Cubic.Matching.PerfectMatchingEdges G) (hN : fiveCoverUnique G F i ⊆ N.val) :
    (depthEdgeSet G 5 (Function.update F i N) 3).card + (fiveCoverDeepIn G F i).card =
      (depthEdgeSet G 5 F 3).card +
        (N.val ∩ (fiveCoverDeepIn G F i ∪ fiveCoverPairOut G F i)).card := by
  classical
  have hDC_sub : fiveCoverDeepIn G F i ∪ fiveCoverPairOut G F i ⊆ G.edgeFinset := by
    intro e he
    rcases mem_union.mp he with h | h
    · exact (mem_filter.mp h).1
    · exact (mem_filter.mp h).1
  have h_L1 : (depthEdgeSet G 5 (Function.update F i N) 3).card =
      ∑ e ∈ G.edgeFinset, (if edgeDepth G 5 (Function.update F i N) e = 3 then (1:ℕ) else 0) := by
    dsimp [depthEdgeSet]
    exact filter_card_eq_sum_ite G.edgeFinset
      (fun e => edgeDepth G 5 (Function.update F i N) e = 3)
  have h_L2 : (fiveCoverDeepIn G F i).card =
      ∑ e ∈ G.edgeFinset, (if edgeDepth G 5 F e = 3 ∧ e ∈ (F i).val then (1:ℕ) else 0) := by
    rw [show fiveCoverDeepIn G F i =
        G.edgeFinset.filter (fun e => edgeDepth G 5 F e = 3 ∧ e ∈ (F i).val) from rfl,
      filter_card_eq_sum_ite]
  have h_R1 : (depthEdgeSet G 5 F 3).card =
      ∑ e ∈ G.edgeFinset, (if edgeDepth G 5 F e = 3 then (1:ℕ) else 0) := by
    dsimp [depthEdgeSet]
    exact filter_card_eq_sum_ite G.edgeFinset (fun e => edgeDepth G 5 F e = 3)
  have h_R2 : (N.val ∩ (fiveCoverDeepIn G F i ∪ fiveCoverPairOut G F i)).card =
      ∑ e ∈ G.edgeFinset,
        (if e ∈ N.val ∧ e ∈ fiveCoverDeepIn G F i ∪ fiveCoverPairOut G F i then (1:ℕ) else 0) := by
    have h_seteq : N.val ∩ (fiveCoverDeepIn G F i ∪ fiveCoverPairOut G F i) =
        G.edgeFinset.filter
          (fun e => e ∈ N.val ∧ e ∈ fiveCoverDeepIn G F i ∪ fiveCoverPairOut G F i) := by
      ext e
      simp only [mem_inter, mem_filter]
      exact ⟨fun h => ⟨hDC_sub h.2, h⟩, fun h => h.2⟩
    rw [h_seteq, filter_card_eq_sum_ite]
  rw [h_L1, h_L2, h_R1, h_R2, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun e he => ?_
  exact replacement_pointwise G hC F h_cov i N hN e he

/-- `prop:fivecoverreplacement`, optimality (O5): in an `a_3`-minimal five-cover,
every allowed replacement `N ⊇ U_i` meets `D_i ∪ C_i` in at least `|D_i|`
edges. -/
theorem five_cover_optimality (G : SimpleGraph V) [DecidableRel G.Adj]
    (hC : IsCubic G) (F : MatchingFamily G 5)
    (h_cov : familyUnion G 5 F = G.edgeFinset)
    (h_min : ∀ (i : Fin 5) (N : Cubic.Matching.PerfectMatchingEdges G),
      fiveCoverUnique G F i ⊆ N.val →
        (depthEdgeSet G 5 (Function.update F i N) 3).card ≥
          (depthEdgeSet G 5 F 3).card)
    (i : Fin 5) (N : Cubic.Matching.PerfectMatchingEdges G) (hN : fiveCoverUnique G F i ⊆ N.val) :
    (N.val ∩ (fiveCoverDeepIn G F i ∪ fiveCoverPairOut G F i)).card ≥
      (fiveCoverDeepIn G F i).card := by
  have h_id := five_cover_replacement_identity G hC F h_cov i N hN
  have h_ge := h_min i N hN
  omega

end SnarkBounds
