module

public import SnarkBounds.Basic
public import SnarkBounds.Boundary
public import SnarkBounds.CyclicConnectivity
public import SnarkBounds.ForestShore
public import SnarkBounds.MatchingFamilies
public import Cubic.Basic
public import Cubic.Matching.External.Edmonds
public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Section 3 of `defect_ratio.tex`: improved bound for cyclic connectivity 4

Paper statement `thm:cc4-uniform-gain` (`defect_ratio.tex`, Theorem 2): every cyclically
4-edge-connected cubic graph `G` satisfies `m_3(G) >= 27/35 + 1/150675`.

This module gives the statement, arithmetic and singleton-side lemma. CC4Perturbation
derives the bound from an admissible perturbation of sufficient size. CC4Assembly
constructs the perturbation and gives the final bound using the cited Edmonds theorem.

Notation: `m_3(G) = maxCovered G 3 / |E(G)|` (`SnarkBounds.maxCovered`, the maximum number of
edges covered by three perfect matchings, repetitions allowed). The statement is multiplied out
to avoid division; for a graph with at least one edge this is the same as `m_3(G) >= c`.
-/

namespace SnarkBounds

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- `thm:cc4-uniform-gain`: every cyclically 4-edge-connected (cyclic connectivity at least 4)
bridgeless cubic graph `G` has a perfect matching and satisfies `m_3(G) >= 27/35 + 1/150675`. -/
def CC4UniformGainStatement (G : SimpleGraph V) [DecidableRel G.Adj] : Prop :=
  IsCubic G → SimpleGraph.HasNoBridge G → CyclicallyAtLeast G 4 →
    ∃ _ : Cubic.Matching.PerfectMatchingEdges G,
      (27 / 35 + 1 / 150675 : ℚ) * (G.edgeFinset.card : ℚ) ≤ (maxCovered G 3 : ℚ)

/-! ## Arithmetic of the proof

The proof of `thm:cc4-uniform-gain` uses `alpha = 2/35` and `beta = 1/35`. -/

/-- The coefficient of `h(F)` in the expected uncovered count is positive. -/
lemma cc4Gain_coeff_value :
    (4 * (2 / 35 : ℚ) / 7 - 3 * (1 / 35 : ℚ) / 5) = 19 / 1225 := by
  norm_num

lemma cc4Gain_coeff_pos : (0 : ℚ) < 4 * (2 / 35 : ℚ) / 7 - 3 * (1 / 35 : ℚ) / 5 := by
  norm_num

/-- `7/5 - 5 alpha >= 1`, used for the odd cuts of size at least 5 not contained in `F`. -/
lemma cc4Gain_two_edge_bound : (1 : ℚ) ≤ 7 / 5 - 5 * (2 / 35 : ℚ) := by
  norm_num

/-- `1/5 - alpha = 1/7`, the lower bound on every edge weight of the second matching. -/
lemma cc4Gain_edge_weight : (1 / 5 : ℚ) - 2 / 35 = 1 / 7 := by
  norm_num

/-- `1/7 - beta > 0`, the positivity of every edge weight of the third matching. -/
lemma cc4Gain_third_edge_pos : (0 : ℚ) < 1 / 7 - 1 / 35 := by
  norm_num

/-- For an odd cut of size `k >= 5` contained in no `F`-cut of the second matching,
`(k+3)/7 - k/35 >= 1` (real `k`). -/
lemma cc4Gain_odd_cut_bound (k : ℝ) (hk : 5 ≤ k) : 1 ≤ (k + 3) / 7 - k / 35 := by
  linarith

/-- Final division step: `m_3 >= (3n/2 - (12n/35 - alpha beta n/164)) / (3n/2) =
27/35 + 4/(3675 * 164) = 27/35 + 1/150675`. -/
lemma cc4Gain_final_ratio (n : ℝ) (hn : 0 < n) :
    (27 / 35 + 1 / 150675 : ℝ) ≤
      (3 * n / 2 - (12 * n / 35 - (2 / 35) * (1 / 35) * n / 164)) / (3 * n / 2) := by
  have hpos : (3 * n / 2) ≠ 0 := by positivity
  have hkey : (3 * n / 2 - (12 * n / 35 - (2 / 35) * (1 / 35) * n / 164)) / (3 * n / 2)
      = 27 / 35 + 4 / (3675 * 164) := by
    field_simp
    ring
  rw [hkey]
  norm_num

/-- The counting chain at the end of `lem:large-perturbation`:
`n <= 4 n_5 + 22 J + e_0`, `J <= b + e_0 + B`, `n_5 <= 4 b`, `e_0 + B/4 <= S` and `b <= 2 S`
give `n <= 164 S`. -/
lemma cc4Gain_counting_chain (n n5 J b e0 B S : ℝ)
    (hn : n ≤ 4 * n5 + 22 * J + e0) (hJ : J ≤ b + e0 + B) (h5 : n5 ≤ 4 * b)
    (hS : e0 + B / 4 ≤ S) (hb : b ≤ 2 * S) (he0 : 0 ≤ e0) :
    n ≤ 164 * S := by
  linarith

/-! ## Structural fact: 3-cuts of cubic graphs of cyclic connectivity 4 are stars -/

/-- The boundary of a singleton consists of its incident edges. -/
lemma edgeBoundary_singleton_eq_incident (G : SimpleGraph V) [DecidableRel G.Adj] (v : V) :
    SimpleGraph.edgeBoundary G {v} = SimpleGraph.incident G v := by
  ext e
  induction e using Sym2.ind with
  | _ x y =>
    simp only [SimpleGraph.edgeBoundary, SimpleGraph.incident, Finset.mem_filter,
      SimpleGraph.mem_edgeFinset, Finset.mem_singleton, exists_eq_left, Sym2.mem_iff]
    constructor
    · rintro ⟨hadj, w, _, he⟩
      have hv : v ∈ s(x, y) := by
        rw [he]
        exact Sym2.mem_mk_left _ _
      exact ⟨hadj, Sym2.mem_iff.mp hv⟩
    · rintro ⟨hadj, h⟩
      rcases h with h | h
      · refine ⟨hadj, y, ?_, ?_⟩
        · intro hyv
          exact G.ne_of_adj hadj (h.symm.trans hyv.symm)
        · rw [h]
      · refine ⟨hadj, x, ?_, ?_⟩
        · intro hxv
          exact G.ne_of_adj hadj (hxv.trans h)
        · rw [h, Sym2.eq_swap]

/-- A cut of size less than four with two nonempty sides has a singleton side. -/
theorem cc4_cut_singleton_side (G : SimpleGraph V) [DecidableRel G.Adj]
    (hC : IsCubic G) (hcyc : CyclicallyAtLeast G 4) (X : Finset V)
    (hXne : X.Nonempty) (hYne : (Finset.univ \ X).Nonempty)
    (h3 : (SimpleGraph.edgeBoundary G X).card < 4) :
    ∃ v : V, X = {v} ∨ Finset.univ \ X = {v} := by
  have hcyc' : SimpleGraph.CyclicallyAtLeast G 4 := hcyc
  -- A cut with both sides cyclic would have at least 4 edges.
  have hnotcyc : ¬ (SimpleGraph.cyclicShore G X ∧ SimpleGraph.cyclicShore G (Finset.univ \ X)) := by
    rintro ⟨h1, h2⟩
    have := hcyc' X ⟨hXne, hYne, h1, h2⟩
    omega
  -- Some side is acyclic; its boundary bound forces it to be a single vertex.
  have hstar : ∃ S : Finset V, (S = X ∨ S = Finset.univ \ X) ∧ S.Nonempty ∧
      (G.induce (S : Set V)).IsAcyclic := by
    by_cases h1 : SimpleGraph.cyclicShore G X
    · have h2 : ¬ SimpleGraph.cyclicShore G (Finset.univ \ X) := fun h2 => hnotcyc ⟨h1, h2⟩
      refine ⟨Finset.univ \ X, Or.inr rfl, hYne, ?_⟩
      unfold SimpleGraph.cyclicShore at h2
      exact not_not.mp h2
    · unfold SimpleGraph.cyclicShore at h1
      exact ⟨X, Or.inl rfl, hXne, not_not.mp h1⟩
  obtain ⟨S, hS, hSne, hSac⟩ := hstar
  have hbS : (SimpleGraph.edgeBoundary G S).card < 4 := by
    rcases hS with rfl | rfl
    · exact h3
    · rw [boundary_compl G X]; exact h3
  have hpos : 0 < S.card := hSne.card_pos
  have hle := card_boundary_ge_of_isAcyclic_of_cubic G hC S hpos hSac
  have hScard : S.card = 1 := by
    omega
  obtain ⟨v, rfl⟩ := Finset.card_eq_one.mp hScard
  exact ⟨v, hS.imp Eq.symm Eq.symm⟩

theorem cubic_cyclic4_three_cut_is_star (G : SimpleGraph V) [DecidableRel G.Adj]
    (hC : IsCubic G) (hcyc : CyclicallyAtLeast G 4) (X : Finset V)
    (h3 : (SimpleGraph.edgeBoundary G X).card = 3) :
    ∃ v : V, SimpleGraph.edgeBoundary G X = SimpleGraph.incident G v := by
  -- The empty side has empty boundary, so both sides are nonempty.
  have hXne : X.Nonempty := by
    by_contra hX
    rw [Finset.not_nonempty_iff_eq_empty] at hX
    subst hX
    simp [SimpleGraph.edgeBoundary] at h3
  have hYne : (Finset.univ \ X).Nonempty := by
    by_contra hY
    rw [Finset.not_nonempty_iff_eq_empty] at hY
    have hb := boundary_compl G X
    rw [hY] at hb
    have h0 : SimpleGraph.edgeBoundary G (∅ : Finset V) = ∅ := by
      simp [SimpleGraph.edgeBoundary]
    rw [h0] at hb
    rw [← hb] at h3
    simp at h3
  obtain ⟨v, hv⟩ := cc4_cut_singleton_side G hC hcyc X hXne hYne (by omega)
  refine ⟨v, ?_⟩
  rcases hv with h | h
  · rw [h, edgeBoundary_singleton_eq_incident]
  · rw [← boundary_compl G X, h, edgeBoundary_singleton_eq_incident]

end SnarkBounds
