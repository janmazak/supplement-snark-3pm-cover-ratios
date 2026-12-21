module

public import SnarkBounds.WeightedOddCutAveraging
public import SnarkBounds.WeightedOddCutHypotheses
public import SnarkBounds.WeightedOddCutThird
public import SnarkBounds.Basic
public import Mathlib.Data.Finset.Card

@[expose] public section

/-!
# Weighted odd-cut bound

Theorem 1 (`thm:cc6lower`) of `defect_ratio.tex`, its proof decomposition, and
two corollaries: Proposition `prop:three-random` (Kaiser, Kral' and Norine, the
covered-edge form of `m_3 >= 27/35`) and the Section 3 baseline with a given first
matching. The fractional weights are rational, while the given edge weights and the
coverage bounds are real. The second and third matchings use the paper's marginal
vectors `z_2` (`hierarchyZ2`) and `z_3` (`oddCutThirdWeight`).
-/

open Finset SimpleGraph Cubic.Matching

namespace SnarkBounds

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- A constant marginal on the uncovered edges leaves at most the complementary
fraction of their weight uncovered. The selected matching also respects tight odd cuts. -/
private theorem choose_on_remainder (G : SimpleGraph V) [DecidableRel G.Adj]
    (x : Sym2 V → ℚ) (D : RationalPMDistribution G x) (w : Sym2 V → ℝ)
    (U : Finset (Sym2 V)) (hU : U ⊆ G.edgeFinset) (q : ℝ)
    (hconstant : ∀ e ∈ U, (x e : ℝ) = q) :
    ∃ N : PerfectMatchingEdges G,
      (∑ e ∈ U \ N.val, w e) ≤ (1 - q) * ∑ e ∈ U, w e ∧
      (∀ X : Finset V, Odd X.card → (∑ e ∈ edgeBoundary G X, x e) = 1 →
        crossingCard G N.val X = 1) := by
  classical
  let c : Sym2 V → ℝ := fun e => if e ∈ U then w e else 0
  obtain ⟨N, haverage, htight⟩ := real_matching_rounding G x D c
  have hcovered : (∑ e ∈ N.val, c e) = ∑ e ∈ U ∩ N.val, w e := by
    dsimp [c]
    rw [← sum_filter, filter_mem_eq_inter, inter_comm]
  have htarget : (∑ e ∈ G.edgeFinset, c e * (x e : ℝ)) = q * ∑ e ∈ U, w e := by
    calc
      _ = ∑ e ∈ G.edgeFinset, (if e ∈ U then q * w e else 0) := by
        apply sum_congr rfl
        intro e _
        by_cases he : e ∈ U
        · simp [c, he, hconstant e he, mul_comm]
        · simp [c, he]
      _ = _ := by
        rw [← sum_filter, filter_mem_eq_inter, inter_eq_right.mpr hU, mul_sum]
  rw [hcovered, htarget] at haverage
  have hsplit := sum_sdiff (f := w) (inter_subset_left : U ∩ N.val ⊆ U)
  have hdiff : U \ (U ∩ N.val) = U \ N.val := by
    ext e
    simp only [mem_sdiff, mem_inter]
    tauto
  rw [hdiff] at hsplit
  refine ⟨N, ?_, htight⟩
  rw [sub_mul, one_mul]
  linarith

/-- Steps two and three of the proof of `thm:cc6lower` in `defect_ratio.tex`, with the
first matching `N₁` given. If `N₁` meets every 3-cut in exactly one edge, then there are
perfect matchings `N₂` and `N₃` such that the weight of the edges outside `N₁` that are
missed by both `N₂` and `N₃` is at most `(r+1)/(2r+1)` times `(r+2)/(2r+3)` times the
weight of the edges outside `N₁`. The rational form of Edmonds' theorem is the premise
`decompose`; the selections are the ones described by the paper's marginals `z_2` and `z_3`. -/
theorem weighted_odd_cut_given_first (G : SimpleGraph V) [DecidableRel G.Adj]
    (r : ℕ) (hr : 2 ≤ r) (hC : IsCubic G) (hB : G.IsBridgeless)
    (hcuts : ∀ X : Finset V, G.IsCyclicCut X → Odd (edgeBoundary G X).card →
      5 ≤ (edgeBoundary G X).card → 2 * r - 1 < (edgeBoundary G X).card)
    (w : Sym2 V → ℝ)
    (decompose : ∀ x : Sym2 V → ℚ, IsFractionalPerfectMatching G x →
      Nonempty (RationalPMDistribution G x))
    (N₁ : PerfectMatchingEdges G)
    (hN₁Three : ∀ X : Finset V, Odd X.card → (edgeBoundary G X).card = 3 →
      crossingCard G N₁.val X = 1) :
    ∃ N₂ N₃ : PerfectMatchingEdges G,
      (∑ e ∈ (G.edgeFinset \ N₁.val) \ (N₂.val ∪ N₃.val), w e) ≤
        ((r : ℝ) + 1) / (2 * (r : ℝ) + 1) * (((r : ℝ) + 2) / (2 * (r : ℝ) + 3)) *
          ∑ e ∈ G.edgeFinset \ N₁.val, w e := by
  classical
  obtain ⟨hOdd, hHierarchy⟩ := paper_odd_cut_hypotheses G r hr hC hB hcuts
  let p : ℝ := 2 * (r : ℝ) + 1
  let q₂ : ℝ := (r : ℝ) / p
  let q₃ : ℝ := ((r : ℝ) + 1) / (p + 2)
  have hp : 0 < p := by dsimp [p]; positivity
  have hp₂ : 0 < p + 2 := by positivity

  -- N₂: z_2(e) = 1/p on N₁ and r/p on its complement.
  let z₂ := hierarchyZ2 G r N₁
  have hz := hierarchyZ2_is_fractional G r hr hC hOdd hHierarchy N₁ hN₁Three
  obtain ⟨D₂⟩ := decompose z₂ hz
  obtain ⟨N₂, hSecond, hSecondTight⟩ :=
    choose_on_remainder G z₂ D₂ w (G.edgeFinset \ N₁.val) sdiff_subset q₂ (by
      intro e he
      obtain ⟨heG, heN₁⟩ := mem_sdiff.mp he
      simp [z₂, hierarchyZ2, heG, heN₁, q₂, p, Rat.cast_div])
  have hq₂ : 0 ≤ 1 - q₂ := by
    apply sub_nonneg.mpr
    apply (div_le_iff₀ hp).2
    dsimp [p]
    linarith [(Nat.cast_nonneg r : 0 ≤ (r : ℝ))]

  -- N₃: z_3 = (p z_2 + 1 - χ_(N₂))/(p+2) on the edges of G.
  let z₃ := oddCutThirdWeight G r N₁ N₂
  have hz' := oddCutThirdWeight_is_fractional G r hr hC hOdd N₁ N₂ hz hSecondTight
  obtain ⟨D₃⟩ := decompose z₃ hz'
  have hU₂sub : (G.edgeFinset \ N₁.val) \ N₂.val ⊆ G.edgeFinset := sdiff_subset.trans sdiff_subset
  obtain ⟨N₃, hThird, _⟩ :=
    choose_on_remainder G z₃ D₃ w ((G.edgeFinset \ N₁.val) \ N₂.val) hU₂sub q₃ (by
      intro e he
      obtain ⟨heU₁, heN₂⟩ := mem_sdiff.mp he
      obtain ⟨heG, heN₁⟩ := mem_sdiff.mp heU₁
      change ((oddCutThirdWeight G r N₁ N₂ e : ℚ) : ℝ) = q₃
      rw [oddCutThirdWeight_off_matchings G r N₁ N₂ e heG heN₁ heN₂]
      push_cast
      dsimp [q₃, p]
      ring)
  have hq₃ : 0 ≤ 1 - q₃ := by
    apply sub_nonneg.mpr
    apply (div_le_iff₀ hp₂).2
    dsimp [p]
    linarith [(Nat.cast_nonneg r : 0 ≤ (r : ℝ))]
  have hUncovered : (G.edgeFinset \ N₁.val) \ (N₂.val ∪ N₃.val) =
      ((G.edgeFinset \ N₁.val) \ N₂.val) \ N₃.val := by
    ext e
    simp only [mem_sdiff, mem_union]
    tauto
  refine ⟨N₂, N₃, ?_⟩
  rw [hUncovered]
  calc
    _ ≤ (1 - q₃) * ∑ e ∈ (G.edgeFinset \ N₁.val) \ N₂.val, w e := hThird
    _ ≤ (1 - q₃) * ((1 - q₂) * ∑ e ∈ G.edgeFinset \ N₁.val, w e) :=
      mul_le_mul_of_nonneg_left hSecond hq₃
    _ = _ := by
      have hden : 2 * (r : ℝ) + 1 + 2 = 2 * (r : ℝ) + 3 := by ring
      have h₁ : 2 * (r : ℝ) + 1 ≠ 0 := ne_of_gt hp
      have h₃ : 2 * (r : ℝ) + 3 ≠ 0 := by positivity
      dsimp [q₃, q₂, p]
      rw [hden]
      field_simp [h₁, h₃]
      ring

/-- The paper's weighted bound (`thm:cc6lower`, Theorem 1 of `defect_ratio.tex`), with the
rational form of Edmonds' theorem supplied as a premise for this graph. The first matching
is the uniform weighting `1/3`; the second and third come from
`weighted_odd_cut_given_first`. -/
theorem weighted_odd_cut_bound_of_decomposition (G : SimpleGraph V) [DecidableRel G.Adj]
    (r : ℕ) (hr : 2 ≤ r) (hC : IsCubic G) (hB : G.IsBridgeless)
    (hcuts : ∀ X : Finset V, G.IsCyclicCut X → Odd (edgeBoundary G X).card →
      5 ≤ (edgeBoundary G X).card → 2 * r - 1 < (edgeBoundary G X).card)
    (w : Sym2 V → ℝ) (_hw : ∀ e ∈ G.edgeFinset, 0 ≤ w e)
    (decompose : ∀ x : Sym2 V → ℚ, IsFractionalPerfectMatching G x →
      Nonempty (RationalPMDistribution G x)) :
    ∃ N₁ N₂ N₃ : PerfectMatchingEdges G,
      (∑ e ∈ G.edgeFinset \ ((N₁.val ∪ N₂.val) ∪ N₃.val), w e) ≤
        (2 * (∑ e ∈ G.edgeFinset, w e) / 3) *
          (((r : ℝ) + 1) * ((r : ℝ) + 2) / ((2 * (r : ℝ) + 1) * (2 * (r : ℝ) + 3))) := by
  classical
  obtain ⟨hOdd, _⟩ := paper_odd_cut_hypotheses G r hr hC hB hcuts
  let W := ∑ e ∈ G.edgeFinset, w e

  -- Step 1: N₁, with marginals x(e) = 1/3.
  let x := uniformWeight G
  obtain ⟨D₁⟩ := decompose x (uniformWeight_is_fractional G hC hOdd)
  obtain ⟨N₁, hFirst, hFirstTight⟩ :=
    choose_on_remainder G x D₁ w G.edgeFinset (Subset.refl _) (1 / 3) (by
      intro e he
      simp [x, uniformWeight, he])
  have hN₁Three : ∀ X : Finset V, Odd X.card → (edgeBoundary G X).card = 3 →
      crossingCard G N₁.val X = 1 := by
    intro X hX hThree
    apply hFirstTight X hX
    calc
      (∑ e ∈ edgeBoundary G X, x e) = ∑ _e ∈ edgeBoundary G X, (1 / 3 : ℚ) := by
        apply sum_congr rfl
        intro e he
        simp [x, uniformWeight, (mem_filter.mp he).1]
      _ = 1 := by norm_num [sum_const, hThree, nsmul_eq_mul]
  have hU₁ : (∑ e ∈ G.edgeFinset \ N₁.val, w e) ≤ 2 * W / 3 := by
    change (∑ e ∈ G.edgeFinset \ N₁.val, w e) ≤ (1 - (1 / 3 : ℝ)) * W at hFirst
    linarith

  -- Steps 2 and 3, for the given first matching.
  obtain ⟨N₂, N₃, hRest⟩ :=
    weighted_odd_cut_given_first G r hr hC hB hcuts w decompose N₁ hN₁Three
  refine ⟨N₁, N₂, N₃, ?_⟩
  have hset : G.edgeFinset \ ((N₁.val ∪ N₂.val) ∪ N₃.val) =
      (G.edgeFinset \ N₁.val) \ (N₂.val ∪ N₃.val) := by
    ext e
    simp only [mem_sdiff, mem_union]
    tauto
  have hc : 0 ≤ ((r : ℝ) + 1) / (2 * (r : ℝ) + 1) * (((r : ℝ) + 2) / (2 * (r : ℝ) + 3)) := by
    positivity
  rw [hset]
  calc
    _ ≤ ((r : ℝ) + 1) / (2 * (r : ℝ) + 1) * (((r : ℝ) + 2) / (2 * (r : ℝ) + 3)) *
          ∑ e ∈ G.edgeFinset \ N₁.val, w e := hRest
    _ ≤ ((r : ℝ) + 1) / (2 * (r : ℝ) + 1) * (((r : ℝ) + 2) / (2 * (r : ℝ) + 3)) *
          (2 * W / 3) := mul_le_mul_of_nonneg_left hU₁ hc
    _ = (2 * W / 3) * (((r : ℝ) + 1) * ((r : ℝ) + 2) /
          ((2 * (r : ℝ) + 1) * (2 * (r : ℝ) + 3))) := by
      rw [div_mul_div_comm]
      ring

/-- Theorem 1 (`thm:cc6lower`) of `defect_ratio.tex`, using the existing cited Edmonds
decomposition of rational fractional perfect matchings. The edge weights in the objective
are real, and there is no sign assumption on them. -/
theorem weighted_odd_cut_bound (G : SimpleGraph V) [DecidableRel G.Adj]
    (r : ℕ) (hr : 2 ≤ r) (hC : IsCubic G) (hB : G.IsBridgeless)
    (hcuts : ∀ X : Finset V, G.IsCyclicCut X → Odd (edgeBoundary G X).card →
      5 ≤ (edgeBoundary G X).card → 2 * r - 1 < (edgeBoundary G X).card)
    (w : Sym2 V → ℝ) (hw : ∀ e ∈ G.edgeFinset, 0 ≤ w e) :
    ∃ N₁ N₂ N₃ : PerfectMatchingEdges G,
      (∑ e ∈ G.edgeFinset \ ((N₁.val ∪ N₂.val) ∪ N₃.val), w e) ≤
        (2 * (∑ e ∈ G.edgeFinset, w e) / 3) *
          (((r : ℝ) + 1) * ((r : ℝ) + 2) / ((2 * (r : ℝ) + 1) * (2 * (r : ℝ) + 3))) :=
  weighted_odd_cut_bound_of_decomposition G r hr hC hB hcuts w hw
    (fun x hx => ⟨External.edmonds_rational_decomposition G x hx⟩)

/-- Proposition `prop:three-random` of `defect_ratio.tex`, the Kaiser, Kral' and Norine
bound in covered-edge form: every bridgeless cubic graph has three perfect matchings whose
union covers at least `27/35` of its edges. It is `weighted_odd_cut_bound` with `r = 2`
(the hypothesis on cyclic cuts is vacuous there, since its sizes are at least `5 > 3`) and
unit weights. -/
theorem three_matchings_cover_27_35 (G : SimpleGraph V) [DecidableRel G.Adj]
    (hC : IsCubic G) (hB : G.IsBridgeless) :
    ∃ N₁ N₂ N₃ : PerfectMatchingEdges G,
      27 * G.edgeFinset.card ≤ 35 * ((N₁.val ∪ N₂.val) ∪ N₃.val).card := by
  classical
  obtain ⟨N₁, N₂, N₃, h⟩ := weighted_odd_cut_bound G 2 (le_refl 2) hC hB
    (fun _ _ _ h5 => by omega) (fun _ => (1 : ℝ)) (fun _ _ => zero_le_one)
  refine ⟨N₁, N₂, N₃, ?_⟩
  have hsub : (N₁.val ∪ N₂.val) ∪ N₃.val ⊆ G.edgeFinset :=
    union_subset (union_subset N₁.property.1 N₂.property.1) N₃.property.1
  have hcard : ((G.edgeFinset \ ((N₁.val ∪ N₂.val) ∪ N₃.val)).card : ℝ) +
      (((N₁.val ∪ N₂.val) ∪ N₃.val).card : ℝ) = (G.edgeFinset.card : ℝ) := by
    exact_mod_cast card_sdiff_add_card_eq_card hsub
  simp only [Finset.sum_const, nsmul_eq_mul, mul_one, Nat.cast_ofNat] at h
  have hconst : ((2 : ℝ) + 1) * ((2 : ℝ) + 2) / ((2 * (2 : ℝ) + 1) * (2 * (2 : ℝ) + 3)) =
      12 / 35 := by norm_num
  rw [hconst] at h
  have key : (27 : ℝ) * G.edgeFinset.card ≤ 35 * ((((N₁.val ∪ N₂.val) ∪ N₃.val).card : ℕ) : ℝ) := by
    linarith
  exact_mod_cast key

/-- Section 3 baseline (`defect_ratio.tex`, the proof for cyclic connectivity at least 4):
for a perfect matching `F` that meets every 3-cut in exactly one edge, there are perfect
matchings `N₂` and `N₃` such that at most `12 n / 35` edges, `n = |V|`, are missed by `F`,
`N₂` and `N₃`. It is `weighted_odd_cut_given_first` with `r = 2` and unit weights; the
number of edges outside `F` is `n`. -/
theorem uncovered_given_first_matching_12_35 (G : SimpleGraph V) [DecidableRel G.Adj]
    (hC : IsCubic G) (hB : G.IsBridgeless) (F : PerfectMatchingEdges G)
    (hF : ∀ X : Finset V, Odd X.card → (edgeBoundary G X).card = 3 →
      crossingCard G F.val X = 1) :
    ∃ N₂ N₃ : PerfectMatchingEdges G,
      35 * (G.edgeFinset \ ((F.val ∪ N₂.val) ∪ N₃.val)).card ≤ 12 * Fintype.card V := by
  classical
  obtain ⟨N₂, N₃, h⟩ := weighted_odd_cut_given_first G 2 (le_refl 2) hC hB
    (fun _ _ _ h5 => by omega) (fun _ => (1 : ℝ))
    (fun x hx => ⟨External.edmonds_rational_decomposition G x hx⟩) F hF
  refine ⟨N₂, N₃, ?_⟩
  have hUeq : G.edgeFinset \ ((F.val ∪ N₂.val) ∪ N₃.val) =
      (G.edgeFinset \ F.val) \ (N₂.val ∪ N₃.val) := by
    ext e
    simp only [mem_sdiff, mem_union]
    tauto
  have hFsub : F.val ⊆ G.edgeFinset := F.property.1
  have hsplit : (G.edgeFinset \ F.val).card + F.val.card = G.edgeFinset.card :=
    card_sdiff_add_card_eq_card hFsub
  have hEdges := cubic_edge_count G hC
  have hMatch := matching_card_eq G F
  have hOutside : (G.edgeFinset \ F.val).card = Fintype.card V := by omega
  rw [hUeq]
  simp only [Finset.sum_const, nsmul_eq_mul, mul_one, Nat.cast_ofNat] at h
  rw [hOutside] at h
  have hconst : ((2 : ℝ) + 1) / (2 * (2 : ℝ) + 1) * (((2 : ℝ) + 2) / (2 * (2 : ℝ) + 3)) =
      12 / 35 := by norm_num
  rw [hconst] at h
  have key : (35 : ℝ) * (((G.edgeFinset \ F.val) \ (N₂.val ∪ N₃.val)).card : ℝ) ≤
      12 * (Fintype.card V : ℝ) := by
    linarith
  exact_mod_cast key

end SnarkBounds
