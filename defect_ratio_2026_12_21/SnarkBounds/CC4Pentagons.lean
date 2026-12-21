module

public import SnarkBounds.CC4Perturbation
import Mathlib.Tactic.Linarith

@[expose] public section

namespace SnarkBounds

open Finset SimpleGraph

variable {V : Type*} [Fintype V] [DecidableEq V]

private lemma cc4_mean_intersection (G : SimpleGraph V) [DecidableRel G.Adj]
    (x : Sym2 V → ℝ) (D : Cubic.Matching.RealPMDistribution G x)
    (K : Finset (Sym2 V)) (hK : K ⊆ G.edgeFinset) (c : ℝ) (hx : ∀ e ∈ K, x e = c) :
    ∑ M : Cubic.Matching.PerfectMatchingEdges G,
      D.mass M * ((M.val ∩ K).card : ℝ) = c * K.card := by
  have h := random_pm_expectation_real G x D (fun e => if e ∈ K then 1 else 0)
  have hleft (M : Cubic.Matching.PerfectMatchingEdges G) :
      (∑ e ∈ M.val, if e ∈ K then (1 : ℝ) else 0) = (M.val ∩ K).card := by
    rw [← sum_filter, filter_mem_eq_inter]
    simp
  simp_rw [hleft] at h
  rw [h]
  calc
    _ = ∑ e ∈ G.edgeFinset, (if e ∈ K then x e else 0) := by
      apply sum_congr rfl
      intro e _
      by_cases hk : e ∈ K <;> simp [hk]
    _ = ∑ e ∈ K, x e := by rw [← sum_filter, filter_mem_eq_inter, inter_eq_right.mpr hK]
    _ = _ := by rw [sum_congr rfl hx]; simp [mul_comm]

/-- An expected intersection size of two, combined with the pointwise upper bound two,
forces every positive-mass matching to meet the set twice. -/
theorem cc4_five_edge_set_hit_twice (G : SimpleGraph V) [DecidableRel G.Adj]
    (x : Sym2 V → ℝ) (D : Cubic.Matching.RealPMDistribution G x)
    (K : Finset (Sym2 V)) (hK : K ⊆ G.edgeFinset) (hKcard : K.card = 5)
    (hx : ∀ e ∈ K, x e = 2 / 5)
    (hmax : ∀ M : Cubic.Matching.PerfectMatchingEdges G, (M.val ∩ K).card ≤ 2) :
    ∀ M, 0 < D.mass M → (M.val ∩ K).card = 2 := by
  have hmean := cc4_mean_intersection G x D K hK _ hx
  norm_num [hKcard] at hmean
  intro M hpos
  by_contra hne
  have hbound := hmax M
  have hlt : (M.val ∩ K).card < 2 := by omega
  have hterm : D.mass M * ((M.val ∩ K).card : ℝ) < D.mass M * 2 := by
    exact mul_lt_mul_of_pos_left (by exact_mod_cast hlt) hpos
  have hsum : ∑ M' : Cubic.Matching.PerfectMatchingEdges G,
      D.mass M' * ((M'.val ∩ K).card : ℝ) <
      ∑ M' : Cubic.Matching.PerfectMatchingEdges G, D.mass M' * 2 := by
    apply Finset.sum_lt_sum
    · intro M' _
      exact mul_le_mul_of_nonneg_left (by exact_mod_cast hmax M') (D.mass_nonneg M')
    · exact ⟨M, mem_univ _, hterm⟩
  rw [hmean, ← Finset.sum_mul, D.total_mass, one_mul] at hsum
  norm_num at hsum

/-- Marginals 1/5 on B give an expected 4/5 of B missed. If each supported outcome
misses at least p edges of B, then 5p <= 4|B|. -/
theorem cc4_pentagon_count_average
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (x : Sym2 V → ℝ) (D : Cubic.Matching.RealPMDistribution G x)
    (B : Finset (Sym2 V)) (hB : B ⊆ G.edgeFinset) (p : ℝ)
    (hx : ∀ e ∈ B, x e = 1 / 5)
    (hpoint : ∀ M, 0 < D.mass M → p ≤ (B \ M.val).card) :
    5 * p ≤ 4 * B.card := by
  have hhit := cc4_mean_intersection G x D B hB _ hx
  have hmissMean : ∑ M : Cubic.Matching.PerfectMatchingEdges G,
      D.mass M * ((B \ M.val).card : ℝ) = (4 / 5) * B.card := by
    have hmiss (M : Cubic.Matching.PerfectMatchingEdges G) :
        ((B \ M.val).card : ℝ) = B.card - (M.val ∩ B).card := by
      have hle : (M.val ∩ B).card ≤ B.card :=
        card_le_card inter_subset_right
      rw [Finset.card_sdiff, Nat.cast_sub hle]
    calc
      _ = ∑ M : Cubic.Matching.PerfectMatchingEdges G,
          D.mass M * (B.card - (M.val ∩ B).card : ℝ) := by
        apply Finset.sum_congr rfl
        intro M hM
        rw [hmiss]
      _ = (∑ M : Cubic.Matching.PerfectMatchingEdges G, D.mass M) * B.card -
          ∑ M : Cubic.Matching.PerfectMatchingEdges G, D.mass M * (M.val ∩ B).card := by
        calc
          _ = ∑ M : Cubic.Matching.PerfectMatchingEdges G,
              (D.mass M * B.card - D.mass M * (M.val ∩ B).card) := by
                apply sum_congr rfl
                intro M hM
                ring
          _ = _ := by rw [sum_sub_distrib, ← sum_mul]
      _ = _ := by rw [D.total_mass, hhit]; ring
  have hsum : p ≤ ∑ M : Cubic.Matching.PerfectMatchingEdges G,
      D.mass M * ((B \ M.val).card : ℝ) := by
    have hterm (M : Cubic.Matching.PerfectMatchingEdges G) :
        p * D.mass M ≤ D.mass M * ((B \ M.val).card : ℝ) := by
      by_cases hpos : 0 < D.mass M
      · rw [mul_comm p]
        exact mul_le_mul_of_nonneg_left (by exact_mod_cast hpoint M hpos)
          (D.mass_nonneg M)
      · have hmle : D.mass M ≤ 0 := le_of_not_gt hpos
        have hzero : D.mass M = 0 := le_antisymm hmle (D.mass_nonneg M)
        simp [hzero]
    calc
      p = ∑ M : Cubic.Matching.PerfectMatchingEdges G, p * D.mass M := by
        calc
          p = p * 1 := by ring
          _ = p * (∑ M : Cubic.Matching.PerfectMatchingEdges G, D.mass M) := by
            rw [D.total_mass]
          _ = ∑ M : Cubic.Matching.PerfectMatchingEdges G, p * D.mass M := by
            rw [Finset.mul_sum]
      _ ≤ ∑ M : Cubic.Matching.PerfectMatchingEdges G,
          D.mass M * ((B \ M.val).card : ℝ) := Finset.sum_le_sum fun M _ => hterm M
  rw [hmissMean] at hsum
  linarith

lemma cc4_five_vertices_hit_at_most_twice (G : SimpleGraph V) [DecidableRel G.Adj]
    (M : Cubic.Matching.PerfectMatchingEdges G) (X : Finset V) (hx : X.card = 5)
    (K : Finset (Sym2 V)) (hk : K ⊆ internalEdges G X) : (M.val ∩ K).card ≤ 2 := by
  have bound : (M.val ∩ K).card * 2 ≤ X.card := by
    calc
      _ = ∑ _e ∈ M.val ∩ K, (2 : ℕ) := by simp
      _ = ∑ e ∈ M.val ∩ K, ∑ v ∈ X, if v ∈ e then 1 else 0 := by
        apply sum_congr rfl
        intro e he
        obtain ⟨hm, he⟩ := mem_inter.mp he
        rw [edge_endpoints_in_set G e (M.property.1 hm) X, ite_eq_left (hk he)]
      _ ≤ ∑ e ∈ M.val, ∑ v ∈ X, if v ∈ e then 1 else 0 :=
        sum_le_sum_of_subset inter_subset_left
      _ = X.card := by
        rw [sum_comm]
        simp_rw [← filter_card_eq_sum_ite, M.property.2]
        simp
  omega

/-- In the unperturbed second-matching distribution, choose a supported
matching that contains two edges of every original pentagon and at least
one fifth of the discarded edges. -/
theorem cc4_select_pentagon_matching
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (x : Sym2 V → ℝ) (D : Cubic.Matching.RealPMDistribution G x)
    (B : Finset (Sym2 V)) (hB : B ⊆ G.edgeFinset)
    (hx : ∀ e ∈ B, x e = 1 / 5)
    (P : Finset (Finset (Sym2 V)))
    (hP : ∀ K ∈ P, K ⊆ G.edgeFinset ∧ K.card = 5 ∧
      ∃ X : Finset V, X.card = 5 ∧ K ⊆ internalEdges G X)
    (hxP : ∀ K ∈ P, ∀ e ∈ K, x e = 2 / 5) :
    ∃ M : Cubic.Matching.PerfectMatchingEdges G, 0 < D.mass M ∧
      (∀ K ∈ P, (M.val ∩ K).card = 2) ∧
      B.card ≤ 5 * (M.val ∩ B).card := by
  let w : Sym2 V → ℝ := fun e => if e ∈ B then 1 else 0
  obtain ⟨M, hp, hav⟩ := random_pm_value_ge_average_real G x D w
  have hmean : ∑ e ∈ G.edgeFinset, w e * x e = (B.card : ℝ) / 5 := by
    calc
      _ = ∑ e ∈ B, x e := by
        calc
          _ = ∑ e ∈ G.edgeFinset, if e ∈ B then x e else 0 := by
            apply sum_congr rfl
            intro e he
            by_cases hb : e ∈ B <;> simp [w, hb]
          _ = _ := by
            rw [← sum_filter, filter_mem_eq_inter, inter_eq_right.mpr hB]
      _ = _ := by
        rw [sum_congr rfl hx]
        simp
        ring
  have hscore : (B.card : ℝ) / 5 ≤ (M.val ∩ B).card := by
    have hscore' : (B.card : ℝ) / 5 ≤ ∑ e ∈ M.val, w e := by
      calc
        _ = ∑ e ∈ G.edgeFinset, w e * x e := hmean.symm
        _ ≤ ∑ e ∈ M.val, w e := hav
    calc
      _ ≤ ∑ e ∈ M.val, w e := hscore'
      _ = (M.val ∩ B).card := by
        dsimp [w]
        rw [← sum_filter, filter_mem_eq_inter]
        simp
  have hhit (K : Finset (Sym2 V)) (hK : K ∈ P) : (M.val ∩ K).card = 2 := by
    obtain ⟨hsub, hcard, X, hxcard, hinternal⟩ := hP K hK
    exact cc4_five_edge_set_hit_twice G x D K hsub hcard
      (fun e he => hxP K hK e he)
      (fun N => cc4_five_vertices_hit_at_most_twice G N X hxcard K hinternal)
      M hp
  refine ⟨M, hp, hhit, ?_⟩
  exact_mod_cast (show (B.card : ℝ) ≤ 5 * (M.val ∩ B).card by linarith)

/-- Apply the unperturbed second marginal to the original pentagons P.
For each matching the new pentagons are disjoint, at least as numerous,
and those outside P each contain a discarded edge. -/
theorem cc4_pentagons_of_discarded_edges (G : SimpleGraph V) [DecidableRel G.Adj]
    (hC : IsCubic G) (hc : CyclicallyAtLeast G 4)
    (F : Cubic.Matching.PerfectMatchingEdges G)
    (P : Finset (Finset (Sym2 V))) (B : Finset (Sym2 V)) (hB : B ⊆ F.val)
    (hP : ∀ K ∈ P, K ⊆ G.edgeFinset \ F.val ∧ K.card = 5 ∧
      ∃ X : Finset V, X.card = 5 ∧ K ⊆ internalEdges G X)
    (hnew : ∀ M : Cubic.Matching.PerfectMatchingEdges G,
      ∃ Q : Finset (Finset (Sym2 V)), P.card ≤ Q.card ∧
        (∀ L ∈ Q, Disjoint L M.val ∧ (L ∉ P → (L ∩ B).Nonempty)) ∧
        (∀ L ∈ Q, ∀ K ∈ Q, L ≠ K → Disjoint L K)) :
    5 * P.card ≤ 4 * B.card := by
  have ha : cc4Admissible G F.val (fun _ => 0) := by simp [cc4Admissible]
  obtain ⟨D⟩ := random_pm_exists_real G _ (cc4X2_fractional G hC hc F _ ha)
  have hB' := hB.trans F.property.1
  have hx : ∀ e ∈ B, cc4X2 G F.val (fun _ => 0) e = 1 / 5 := by
    intro e he
    simp [cc4X2, hB' he, hB he]
  have hxP : ∀ K ∈ P, ∀ e ∈ K, cc4X2 G F.val (fun _ => 0) e = 2 / 5 := by
    intro K hK e he
    obtain ⟨hsub, _, _, _, _⟩ := hP K hK
    obtain ⟨hg, hf⟩ := mem_sdiff.mp (hsub he)
    norm_num [cc4X2, hg, hf]
  obtain ⟨M, hp, hhit, hscore⟩ :=
    cc4_select_pentagon_matching G _ D B hB' hx P (fun K hK => by
      obtain ⟨hsub, hcard, X, hxcard, hinternal⟩ := hP K hK
      exact ⟨hsub.trans sdiff_subset, hcard, X, hxcard, hinternal⟩) hxP
  obtain ⟨Q, hsize, hQ, hd⟩ := hnew M
  have pick : ∀ L ∈ Q, ∃ e ∈ L, e ∈ B \ M.val := by
    intro L hL
    obtain ⟨hm, hb⟩ := hQ L hL
    have hn : L ∉ P := by
      intro h
      have hh := hhit L h
      rw [disjoint_iff_inter_eq_empty.mp hm.symm, card_empty] at hh
      omega
    obtain ⟨e, he⟩ := hb hn
    obtain ⟨hl, he⟩ := mem_inter.mp he
    exact ⟨e, hl, mem_sdiff.mpr ⟨he, disjoint_left.mp hm hl⟩⟩
  classical
  by_cases hn : Q.Nonempty
  · obtain ⟨L, hl⟩ := hn
    obtain ⟨e, heB, heMiss⟩ := pick L hl
    let : Nonempty (Sym2 V) := ⟨e⟩
    choose! f hf hf' using pick
    have hQle : Q.card ≤ (B \ M.val).card := by
      apply card_le_card_of_injOn f (fun L hl => hf' L hl)
      intro A ha C hc he
      by_contra hne
      exact disjoint_left.mp (hd A ha C hc hne) (hf A ha) (he.symm ▸ hf C hc)
    have split := card_sdiff_add_card_inter B M.val
    rw [inter_comm B M.val] at split
    omega
  · rw [not_nonempty_iff_eq_empty.mp hn, card_empty] at hsize
    omega

end SnarkBounds
