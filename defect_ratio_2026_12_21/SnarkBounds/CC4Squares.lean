module

public import SnarkBounds.CC4VertexSums
public import SnarkBounds.OddCutPolytope

@[expose] public section

namespace SnarkBounds

open Finset SimpleGraph

variable {V : Type*} [Fintype V] [DecidableEq V]

private lemma cc4_incidence_double_count (G : SimpleGraph V) [DecidableRel G.Adj]
    (w : Sym2 V → ℝ) :
    ∑ v, ∑ e ∈ SimpleGraph.incident G v, w e =
      2 * ∑ e ∈ G.edgeFinset, w e := by
  have hdouble := sum_vertex_mul_incident G w (fun _ => 1)
  have hend : ∀ e ∈ G.edgeFinset,
      ∑ v, (if v ∈ e then (1 : ℝ) else 0) = 2 := by
    intro e he
    obtain ⟨a, b, rfl⟩ := sym2_exists e
    have hab := G.ne_of_adj (SimpleGraph.mem_edgeFinset.mp he)
    have eq := sum_ite_mem_pair (𝕜 := ℝ) (fun _ : V => (1 : ℤ)) a b hab
    norm_num at eq
    rw [Finset.sum_boole]
    exact eq
  calc
    _ = ∑ e ∈ G.edgeFinset, w e * ∑ v, (if v ∈ e then (1 : ℝ) else 0) := by
      simpa using hdouble
    _ = ∑ e ∈ G.edgeFinset, w e * 2 := by
      apply Finset.sum_congr rfl
      intro e he
      rw [hend e he]
    _ = 2 * ∑ e ∈ G.edgeFinset, w e := by rw [← sum_mul, mul_comm]

lemma cc4_zero_vertex_sums_total (G : SimpleGraph V) [DecidableRel G.Adj]
    (h : Sym2 V → ℝ)
    (hzero : ∀ v, ∑ e ∈ SimpleGraph.incident G v, h e = 0) :
    ∑ e ∈ G.edgeFinset, h e = 0 := by
  have hcount := cc4_incidence_double_count G h
  simp only [hzero, sum_const_zero] at hcount
  linarith

lemma cc4_zero_sum_matching_complement (G : SimpleGraph V) [DecidableRel G.Adj]
    (F : Finset (Sym2 V)) (h : Sym2 V → ℝ)
    (hF : F ⊆ G.edgeFinset) (htotal : ∑ e ∈ G.edgeFinset, h e = 0) :
    ∑ e ∈ G.edgeFinset \ F, h e = -(∑ e ∈ F, h e) := by
  linarith [sum_sdiff (f := h) hF]

variable (G : SimpleGraph V) [DecidableRel G.Adj]

/-- At each vertex the weight of the matching edge is minus the sum of the
other two weights. Each edge occurs at exactly two vertices. -/
lemma cc4_matching_squares (hC : IsCubic G) (F : Cubic.Matching.PerfectMatchingEdges G)
    (h : Sym2 V → ℝ) (hz : ∀ v, ∑ e ∈ incident G v, h e = 0) :
    ∑ e ∈ F.val, h e ^ 2 ≤ 2 * ∑ e ∈ G.edgeFinset \ F.val, h e ^ 2 := by
  let w := fun e => if e ∈ F.val then h e ^ 2 else -2 * h e ^ 2
  have split (S : Finset (Sym2 V)) :
      ∑ e ∈ S, w e = (∑ e ∈ S ∩ F.val, h e ^ 2) - 2 * ∑ e ∈ S \ F.val, h e ^ 2 := by
    rw [← filter_mem_eq_inter, sdiff_eq_filter, sum_filter, sum_filter, mul_sum, ← sum_sub_distrib]
    apply sum_congr rfl
    intro e _
    by_cases he : e ∈ F.val <;> simp [he, w]
  have local_bound (v : V) : ∑ e ∈ incident G v, w e ≤ 0 := by
    obtain ⟨a, ha⟩ := card_eq_one.mp (cc4_incident_matching G F v)
    obtain ⟨b, c, hbc, hbc'⟩ := card_eq_two.mp (cc4_incident_missing G hC F v)
    have hv := sum_sdiff (f := h) (inter_subset_left : incident G v ∩ F.val ⊆ incident G v)
    have hd : incident G v \ (incident G v ∩ F.val) = incident G v \ F.val := by
      ext e
      simp only [mem_sdiff, mem_inter]
      tauto
    rw [hd, hz, ha, hbc'] at hv
    rw [split, ha, hbc']
    simp [hbc] at hv ⊢
    have he : h a = -(h b + h c) := by linarith
    rw [he]
    nlinarith [sq_nonneg (h b - h c)]
  have hs := sum_nonpos (s := (univ : Finset V)) (fun v _ => local_bound v)
  rw [cc4_incidence_double_count, split, inter_eq_right.mpr F.property.1] at hs
  linarith

/-- Count the incidences of the saturated edges in T. At a vertex the two
nonmatching squares pay for every such incidence with a factor of two. -/
lemma cc4_saturated_bound (hC : IsCubic G) (F : Cubic.Matching.PerfectMatchingEdges G)
    (h : Sym2 V → ℝ) (hz : ∀ v, ∑ e ∈ incident G v, h e = 0)
    (T : Finset (Sym2 V)) (ht : T ⊆ G.edgeFinset) (hs : ∀ e ∈ T, |h e| = 1) :
    (T.card : ℝ) ≤ 2 * ∑ e ∈ G.edgeFinset \ F.val, h e ^ 2 := by
  let t := fun e => if e ∈ T then (1 : ℝ) else 0
  let q := fun e => if e ∉ F.val then h e ^ 2 else 0
  have one (e) : t e ≤ 1 := by by_cases he : e ∈ T <;> simp [t, he]
  have sat (e) (he : e ∈ T) : h e ^ 2 = 1 := by rw [← sq_abs, hs e he, one_pow]
  have local_bound (v : V) :
      ∑ e ∈ incident G v, t e ≤ 2 * ∑ e ∈ incident G v, q e := by
    obtain ⟨a, ha⟩ := card_eq_one.mp (cc4_incident_matching G F v)
    obtain ⟨b, c, hbc, hbc'⟩ := card_eq_two.mp (cc4_incident_missing G hC F v)
    have split (w : Sym2 V → ℝ) : ∑ e ∈ incident G v, w e = w b + w c + w a := by
      have hv := sum_sdiff (f := w) (inter_subset_left : incident G v ∩ F.val ⊆ incident G v)
      have hd : incident G v \ (incident G v ∩ F.val) = incident G v \ F.val := by
        ext e
        simp only [mem_sdiff, mem_inter]
        tauto
      rw [hd, ha, hbc'] at hv
      simp [hbc] at hv
      linarith
    have hv := split h
    rw [hz] at hv
    have hq : ∑ e ∈ incident G v, q e = h b ^ 2 + h c ^ 2 := by
      simp only [q, ← sum_filter, ← sdiff_eq_filter, hbc']
      simp [hbc]
    rw [split, hq]
    by_cases hb : b ∈ T
    · by_cases hc : c ∈ T
      · linarith [one a, one b, one c, sat b hb, sat c hc]
      · rw [show t c = 0 from ite_eq_right hc]
        linarith [one a, one b, sat b hb, sq_nonneg (h c)]
    rw [show t b = 0 from ite_eq_right hb]
    by_cases hc : c ∈ T
    · linarith [one a, one c, sat c hc, sq_nonneg (h b)]
    rw [show t c = 0 from ite_eq_right hc]
    by_cases hat : a ∈ T
    · have he : h a = -(h b + h c) := by linarith
      have ha' := sat a hat
      rw [he] at ha'
      nlinarith [one a, sq_nonneg (h b - h c)]
    · rw [show t a = 0 from ite_eq_right hat]
      linarith [sq_nonneg (h b), sq_nonneg (h c)]
  have total := sum_le_sum (s := (univ : Finset V)) fun v _ => local_bound v
  rw [← mul_sum, cc4_incidence_double_count, cc4_incidence_double_count] at total
  have ht' : ∑ e ∈ G.edgeFinset, t e = (T.card : ℝ) := by
    simp [t, inter_eq_right.mpr ht]
  have hq' : ∑ e ∈ G.edgeFinset, q e = ∑ e ∈ G.edgeFinset \ F.val, h e ^ 2 := by
    simp only [q, ← sum_filter, ← sdiff_eq_filter]
  rw [ht', hq'] at total
  linarith

end SnarkBounds
