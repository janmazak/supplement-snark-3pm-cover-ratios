module

public import SnarkBounds.CC4Quotient
public import SnarkBounds.CC4CycleSupport
public import SnarkBounds.CC4Incidence
public import SnarkBounds.CC4Branches
public import SnarkBounds.CC4SplitBlocks

@[expose] public section

/-!
# Theorem 2: coverage in cyclically 4-edge-connected cubic graphs

The tree construction uncrosses a shore and splits a block at each step.
The only external mathematical input to the final result is the cited
real Edmonds decomposition used to sample perfect matchings.
-/

namespace SnarkBounds
open Finset SimpleGraph Cubic.Matching
open scoped Classical

variable {V : Type*} [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]

/-- For the final count it suffices to compare the two constructed weightings. -/
theorem cc4_large_perturbation_of_counts (G : SimpleGraph V) [DecidableRel G.Adj]
    (F : Cubic.Matching.PerfectMatchingEdges G) (n5 f ne b B : ℕ)
    (hn : Fintype.card V ≤ 4 * n5 + 22 * f + ne)
    (hf : f ≤ b + ne + B) (h5 : n5 ≤ 4 * b)
    (hquot : ∃ h : Sym2 V → ℝ, cc4Admissible G F.val h ∧
      (b : ℝ) ≤ 2 * ∑ e ∈ G.edgeFinset \ F.val, h e ^ 2)
    (halt : ∃ h : Sym2 V → ℝ, cc4Admissible G F.val h ∧
      (ne : ℝ) + B / 4 ≤ ∑ e ∈ G.edgeFinset \ F.val, h e ^ 2) :
    ∃ h : Sym2 V → ℝ, cc4Admissible G F.val h ∧
      (Fintype.card V : ℝ) / 164 ≤ ∑ e ∈ G.edgeFinset \ F.val, h e ^ 2 := by
  obtain ⟨g, hg, hgb⟩ := hquot
  obtain ⟨k, hk, hks⟩ := halt
  let s := fun w : Sym2 V → ℝ => ∑ e ∈ G.edgeFinset \ F.val, w e ^ 2
  have hmax := cc4Gain_counting_chain (Fintype.card V) n5 f b ne B (max (s g) (s k))
    (by exact_mod_cast hn) (by exact_mod_cast hf) (by exact_mod_cast h5)
    (hks.trans (le_max_right _ _))
    (hgb.trans (mul_le_mul_of_nonneg_left (le_max_left _ _) (by norm_num)))
    (Nat.cast_nonneg _)
  rcases le_total (s g) (s k) with h | h
  · rw [max_eq_right h] at hmax
    exact ⟨k, hk, show (Fintype.card V : ℝ) / 164 ≤ s k by linarith⟩
  · rw [max_eq_left h] at hmax
    exact ⟨g, hg, show (Fintype.card V : ℝ) / 164 ≤ s g by linarith⟩

/-- Select the first matching and obtain both estimates involving the number
of discarded edges, without assuming the existence of a minimizing matching. -/
theorem cc4_first_matching (hC : IsCubic G) (hc : CyclicallyAtLeast G 4) :
    ∃ F : PerfectMatchingEdges G,
      (∀ M : PerfectMatchingEdges G, (cc4Pentagons G F).card ≤ (cc4Pentagons G M).card) ∧
      5 * (cc4Pentagons G F).card ≤ 4 * cc4DiscardCount G F ∧
      ∃ h : Sym2 V → ℝ, cc4Admissible G F.val h ∧
        (cc4DiscardCount G F : ℝ) ≤ 2 * ∑ e ∈ G.edgeFinset \ F.val, h e ^ 2 := by
  have hex : Nonempty (PerfectMatchingEdges G) := by
    cases isEmpty_or_nonempty V with
    | inl he =>
      exact ⟨⟨∅, empty_subset _, fun v => isEmptyElim v⟩⟩
    | inr hn =>
      have hcub := isCubic_shared_of_isCubic G hC
      have hb := SimpleGraph.hasNoBridge_of_cubic_of_cyclicallyAtLeast_four G hcub hc
      have hconn := SimpleGraph.connected_of_cubic_of_cyclicallyAtLeast_four G hcub hc
      exact nonempty_perfectMatching_of_connected G hC hb hconn
  obtain ⟨F₀⟩ := hex
  obtain ⟨F, _, hmin⟩ := exists_min_image univ (fun M => (cc4Pentagons G M).card)
    ⟨F₀, mem_univ _⟩
  have hleast := fun M => hmin M (mem_univ M)
  exact ⟨F, hleast, cc4_pentagon_bound G hC hc F hleast, cc4_quotient_bound G hC F⟩

/-- Conditional reduction of Theorem 2. The remaining hypothesis supplies
the region count, the split of internal edges and the alternating weighting.
The minimizing matching, quotient bound and pentagon estimate are proved here. -/
theorem cc4_uniform_gain_of_region_estimates
    (hregions : IsCubic G → CyclicallyAtLeast G 4 →
      ∀ F : PerfectMatchingEdges G, ∃ f ne B : ℕ,
        Fintype.card V ≤ 4 * (5 * (cc4Pentagons G F).card) + 22 * f + ne ∧
        f ≤ cc4DiscardCount G F + ne + B ∧
        ∃ h : Sym2 V → ℝ, cc4Admissible G F.val h ∧
          (ne : ℝ) + B / 4 ≤ ∑ e ∈ G.edgeFinset \ F.val, h e ^ 2) :
    CC4UniformGainStatement G := by
  apply cc4_uniform_gain_of_large_perturbation G
  intro hC hc
  obtain ⟨F, _, h5, hq⟩ := cc4_first_matching G hC hc
  obtain ⟨f, ne, B, hn, hf, halt⟩ := hregions hC hc F
  exact ⟨F, cc4_large_perturbation_of_counts G F _ f ne _ B hn hf h5 hq halt⟩

/-- Lemma 9. -/
theorem cc4_region_tree [Nonempty V] (hC : IsCubic G) (hc : CyclicallyAtLeast G 4)
    (F : PerfectMatchingEdges G) :
    ∃ T : SimpleGraph ↥(cc4Regions G F), CC4Displays G F T :=
  cc4_tree_of_split G F hC hc (cc4_split_node G F)

/-- Lemma 11, including the case of at most one region. -/
theorem cc4_region_bound (hC : IsCubic G) (hc : CyclicallyAtLeast G 4)
    (F : PerfectMatchingEdges G) :
    Fintype.card V ≤ 4 * (5 * (cc4Pentagons G F).card) +
      22 * (cc4Internal G F).card + (cc4EvenVertices G F).card :=
  cc4_region_bound_of_tree G F hC hc (fun _ => cc4_region_tree G hC hc F)

/-- Lemma 8 for any matching minimizing the number of pentagons. -/
theorem cc4_large_perturbation (hC : IsCubic G) (hc : CyclicallyAtLeast G 4)
    (F : PerfectMatchingEdges G)
    (hmin : ∀ M : PerfectMatchingEdges G, (cc4Pentagons G F).card ≤ (cc4Pentagons G M).card) :
    ∃ h : Sym2 V → ℝ, cc4Admissible G F.val h ∧
      (Fintype.card V : ℝ) / 164 ≤ ∑ e ∈ G.edgeFinset \ F.val, h e ^ 2 := by
  exact cc4_large_perturbation_of_counts G F _ _ _ _ _
    (cc4_region_bound G hC hc F)
    (cc4_internal_split G F)
    (cc4_pentagon_bound G hC hc F hmin) (cc4_quotient_bound G hC F)
    (cc4_alternating_weighting G F hC)

/-- Theorem 2 multiplied by the number of edges, valid even on the empty graph. -/
theorem cc4_uniform_gain (hC : IsCubic G) (hc : CyclicallyAtLeast G 4) :
    (27 / 35 + 1 / 150675 : ℚ) * (G.edgeFinset.card : ℚ) ≤ (maxCovered G 3 : ℚ) := by
  obtain ⟨F, hmin, _, _⟩ := cc4_first_matching G hC hc
  obtain ⟨h, ha, hs⟩ := cc4_large_perturbation G hC hc F hmin
  exact cc4_coverage_of_perturbation G hC hc F h ha hs (random_pm_exists_real G)

/-- The original project statement, including existence of a perfect matching. -/
theorem cc4_uniform_gain_statement : CC4UniformGainStatement G := by
  intro hC _ hc
  obtain ⟨F, _⟩ := cc4_first_matching G hC hc
  exact ⟨F, cc4_uniform_gain G hC hc⟩

/-- Theorem 2 in the ratio form used in the paper. -/
theorem cc4_coverage_ratio [Nonempty V] (hC : IsCubic G) (hc : CyclicallyAtLeast G 4) :
    (27 / 35 + 1 / 150675 : ℚ) ≤ (maxCovered G 3 : ℚ) / G.edgeFinset.card := by
  have pos : 0 < G.edgeFinset.card := by
    have := cubic_edge_count G hC
    have := Fintype.card_pos (α := V)
    omega
  exact (le_div_iff₀ (by exact_mod_cast pos : (0 : ℚ) < G.edgeFinset.card)).mpr
    (cc4_uniform_gain G hC hc)

end SnarkBounds
