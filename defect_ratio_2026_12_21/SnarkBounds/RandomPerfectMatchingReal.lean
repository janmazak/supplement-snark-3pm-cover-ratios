module

public import SnarkBounds.EdmondsReal
public import SnarkBounds.EdmondsAxiom
public import SnarkBounds.WeightedOddCutAveraging

@[expose] public section

/-!
# Random perfect matchings over the reals (paper Lemma "Random perfect matchings")

Real-valued version of `SnarkBounds.RandomPerfectMatching`. A fractional perfect matching `x` is a
real edge weighting satisfying the conditions of the paper: nonnegativity, vertex sums `1`, and
`x(K) >= 1` for every odd cut `K = delta(X)`. A random perfect matching with marginals `x` is a
`Cubic.Matching.RealPMDistribution G x`; its values are the perfect matchings of positive mass.

Part (a) uses the local real axiom `Cubic.Matching.External.edmonds_real_decomposition`. Parts (b)
and (c) use no axiom beyond Lean's standard ones. The generic helper `indexed_matching_average` is
reused unchanged; the crossing lemmas are real copies of the rational ones in
`SnarkBounds.EdmondsAxiom`, and `odd_crossing_ge_one` is reused unchanged.
-/

namespace SnarkBounds

open Finset SimpleGraph

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- (a) A real fractional perfect matching is the marginal vector of a random perfect matching.
Uses the real Edmonds axiom. -/
theorem random_pm_exists_real (G : SimpleGraph V) [DecidableRel G.Adj] (x : Sym2 V → ℝ)
    (hx : Cubic.Matching.IsRealFractionalPerfectMatching G x) :
    Nonempty (Cubic.Matching.RealPMDistribution G x) :=
  ⟨Cubic.Matching.External.edmonds_real_decomposition G x hx⟩

/-- (b, identity) The expected real weight of a random perfect matching with marginals `x` is
`∑ e, w e * x e`, for every real edge weighting `w`. -/
theorem random_pm_expectation_real (G : SimpleGraph V) [DecidableRel G.Adj] (x : Sym2 V → ℝ)
    (D : Cubic.Matching.RealPMDistribution G x) (w : Sym2 V → ℝ) :
    ∑ M : Cubic.Matching.PerfectMatchingEdges G,
        D.mass M * (∑ e ∈ M.val, w e) =
      ∑ e ∈ G.edgeFinset, w e * x e :=
  indexed_matching_average G (fun M : Cubic.Matching.PerfectMatchingEdges G => M) D.mass x
    (fun e he => (D.edge_marginal e he).symm) w

/-- (b) For every real edge weighting `w`, some value of `D` (a perfect matching of positive mass)
has weight at least `∑ e, w e * x e`. -/
theorem random_pm_value_ge_average_real (G : SimpleGraph V) [DecidableRel G.Adj] (x : Sym2 V → ℝ)
    (D : Cubic.Matching.RealPMDistribution G x) (w : Sym2 V → ℝ) :
    ∃ M : Cubic.Matching.PerfectMatchingEdges G, 0 < D.mass M ∧
      ∑ e ∈ G.edgeFinset, w e * x e ≤ ∑ e ∈ M.val, w e := by
  classical
  by_contra hcon
  simp only [not_exists, not_and, not_le] at hcon
  have hlt : ∑ M : Cubic.Matching.PerfectMatchingEdges G,
        D.mass M * (∑ e ∈ M.val, w e) <
      ∑ M : Cubic.Matching.PerfectMatchingEdges G,
        D.mass M * (∑ e ∈ G.edgeFinset, w e * x e) := by
    apply Finset.sum_lt_sum
    · intro M _
      rcases eq_or_lt_of_le (D.mass_nonneg M) with h0 | hpos
      · rw [← h0]
        simp
      · exact mul_le_mul_of_nonneg_left (le_of_lt (hcon M hpos)) (le_of_lt hpos)
    · obtain ⟨M0, hM0⟩ : ∃ M0 : Cubic.Matching.PerfectMatchingEdges G, 0 < D.mass M0 := by
        by_contra hz
        simp only [not_exists, not_lt] at hz
        have hzero : ∑ M : Cubic.Matching.PerfectMatchingEdges G, D.mass M = 0 :=
          Finset.sum_eq_zero (fun M _ => le_antisymm (hz M) (D.mass_nonneg M))
        rw [D.total_mass] at hzero
        norm_num at hzero
      exact ⟨M0, mem_univ _, mul_lt_mul_of_pos_left (hcon M0 hM0) hM0⟩
  have hsum : ∑ M : Cubic.Matching.PerfectMatchingEdges G,
        D.mass M * (∑ e ∈ G.edgeFinset, w e * x e) =
      ∑ e ∈ G.edgeFinset, w e * x e := by
    rw [← Finset.sum_mul, D.total_mass, one_mul]
  rw [random_pm_expectation_real G x D w, hsum] at hlt
  exact lt_irrefl _ hlt

/-- (b) Corollary: for a real fractional perfect matching `x` and a real edge weighting `w`, some
perfect matching `N` of `G` satisfies `w(N) >= ∑ e, w e * x e`. Uses the real Edmonds axiom. -/
theorem exists_pm_average_ge_real (G : SimpleGraph V) [DecidableRel G.Adj] (x : Sym2 V → ℝ)
    (hx : Cubic.Matching.IsRealFractionalPerfectMatching G x) (w : Sym2 V → ℝ) :
    ∃ N : Cubic.Matching.PerfectMatchingEdges G,
      ∑ e ∈ G.edgeFinset, w e * x e ≤ ∑ e ∈ N.val, w e := by
  obtain ⟨D⟩ := random_pm_exists_real G x hx
  obtain ⟨N, _, hN⟩ := random_pm_value_ge_average_real G x D w
  exact ⟨N, hN⟩

/-- The expected crossing number of a random perfect matching across `delta(X)` is the marginal
weight of `delta(X)`. -/
lemma expected_crossing_real (G : SimpleGraph V) [DecidableRel G.Adj] (x : Sym2 V → ℝ)
    (D : Cubic.Matching.RealPMDistribution G x) (X : Finset V) :
    ∑ M : Cubic.Matching.PerfectMatchingEdges G, D.mass M * (crossingCard G M.val X : ℝ) =
      ∑ e ∈ SimpleGraph.edgeBoundary G X, x e := by
  dsimp [crossingCard]
  have h_swap : (∑ M : Cubic.Matching.PerfectMatchingEdges G,
      D.mass M * ((M.val ∩ SimpleGraph.edgeBoundary G X).card : ℝ)) =
      ∑ M : Cubic.Matching.PerfectMatchingEdges G,
        ∑ e ∈ SimpleGraph.edgeBoundary G X, (if e ∈ M.val then D.mass M else 0) := by
    apply Finset.sum_congr rfl
    intro M _
    have h_filt : ((M.val ∩ SimpleGraph.edgeBoundary G X).card : ℝ) =
        ∑ e ∈ SimpleGraph.edgeBoundary G X, (if e ∈ M.val then (1 : ℝ) else 0) := by
      rw [inter_comm]
      have : (SimpleGraph.edgeBoundary G X ∩ M.val).card =
          ∑ e ∈ SimpleGraph.edgeBoundary G X ∩ M.val, (1 : ℝ) := by
        simp only [sum_const, nsmul_eq_mul, mul_one]
      rw [this, ← Finset.sum_filter, filter_mem_eq_inter]
    rw [h_filt, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro e _
    split_ifs <;> ring
  rw [h_swap, Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro e he
  have heG : e ∈ G.edgeFinset := (mem_filter.mp he).1
  exact D.edge_marginal e heG

/-- If an odd cut `delta(X)` has marginal weight `1`, then every matching of positive mass crosses
it exactly once. -/
lemma tight_cut_support_crossing_one_real (G : SimpleGraph V) [DecidableRel G.Adj]
    (x : Sym2 V → ℝ) (D : Cubic.Matching.RealPMDistribution G x) (X : Finset V) (hX : Odd X.card)
    (h_tight : ∑ e ∈ SimpleGraph.edgeBoundary G X, x e = 1)
    (M : Cubic.Matching.PerfectMatchingEdges G) (hM_pos : 0 < D.mass M) :
    crossingCard G M.val X = 1 := by
  have h_exp := expected_crossing_real G x D X
  have h_ge1 : ∀ M' : Cubic.Matching.PerfectMatchingEdges G, (crossingCard G M'.val X : ℝ) ≥ 1 := by
    intro M'
    have := odd_crossing_ge_one G M' X hX
    exact_mod_cast this
  have h_term_nonneg : ∀ M' : Cubic.Matching.PerfectMatchingEdges G,
      0 ≤ D.mass M' * ((crossingCard G M'.val X : ℝ) - 1) := by
    intro M'
    exact mul_nonneg (D.mass_nonneg M') (by linarith [h_ge1 M'])
  have h_sum_zero : ∑ M' : Cubic.Matching.PerfectMatchingEdges G,
      D.mass M' * ((crossingCard G M'.val X : ℝ) - 1) = 0 := by
    calc ∑ M' : Cubic.Matching.PerfectMatchingEdges G,
          D.mass M' * ((crossingCard G M'.val X : ℝ) - 1)
        = (∑ M' : Cubic.Matching.PerfectMatchingEdges G, D.mass M' * (crossingCard G M'.val X : ℝ))
          - ∑ M' : Cubic.Matching.PerfectMatchingEdges G, D.mass M' := by
          rw [← Finset.sum_sub_distrib]
          apply Finset.sum_congr rfl
          intro M' _
          ring
      _ = (∑ e ∈ SimpleGraph.edgeBoundary G X, x e) - 1 := by rw [h_exp, D.total_mass]
      _ = 0 := by rw [h_tight, sub_self]
  have h_each_zero := (Finset.sum_eq_zero_iff_of_nonneg (fun M' _ => h_term_nonneg M')).mp
    h_sum_zero M (mem_univ M)
  have h_diff_zero : (crossingCard G M.val X : ℝ) - 1 = 0 := by
    rcases mul_eq_zero.mp h_each_zero with h | h
    · linarith
    · exact h
  exact_mod_cast (by linarith : (crossingCard G M.val X : ℝ) = 1)

/-- (c) If `X` is an odd set with `x(delta(X)) = 1` for the marginals `x` of a random perfect matching
`D`, then every value of `D` meets the odd cut `delta(X)` in exactly one edge. -/
theorem random_pm_odd_cut_once_real (G : SimpleGraph V) [DecidableRel G.Adj] (x : Sym2 V → ℝ)
    (D : Cubic.Matching.RealPMDistribution G x) (X : Finset V) (hX : Odd X.card)
    (h_tight : ∑ e ∈ SimpleGraph.edgeBoundary G X, x e = 1)
    (M : Cubic.Matching.PerfectMatchingEdges G) (hM : 0 < D.mass M) :
    (M.val ∩ SimpleGraph.edgeBoundary G X).card = 1 :=
  tight_cut_support_crossing_one_real G x D X hX h_tight M hM

end SnarkBounds

#print axioms SnarkBounds.random_pm_exists_real
#print axioms SnarkBounds.random_pm_expectation_real
#print axioms SnarkBounds.random_pm_value_ge_average_real
#print axioms SnarkBounds.exists_pm_average_ge_real
#print axioms SnarkBounds.random_pm_odd_cut_once_real
