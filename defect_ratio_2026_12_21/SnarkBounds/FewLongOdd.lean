module

public import SnarkBounds.MatchingFamilies
public import SnarkBounds.CommonSeven
public import SnarkBounds.CutAvoidance
public import SnarkBounds.KKNPair
public import SnarkBounds.StructuralBoundary
public import SnarkBounds.Arithmetic
public import Cubic.Matching.External.Edmonds
public import Cubic.Basic

@[expose] public section


namespace SnarkBounds

open SimpleGraph Finset

variable {V : Type*} [Fintype V] [DecidableEq V]

-- Work Package 3B: Few full seven-cuts (thm:fewseven).

/-- Structure representing a 2-factor with bound on the excess length of odd components beyond pentagons. -/
structure FewLongOddFactor (G : SimpleGraph V) [DecidableRel G.Adj] (delta : ℕ) where
  F : Finset (Sym2 V)
  F_sub : F ⊆ G.edgeFinset
  F_is_two_factor : ∀ v : V, (G.edgeFinset.filter (fun e => v ∈ e ∧ e ∈ F)).card = 2
  excess_delta_bound : delta ≤ 28

/-- Selection of M2 avoiding b <= 14 full 7-cuts and bounding conditioned overlap with M1. -/
theorem few_seven_second_matching_selection
    (G : SimpleGraph V) [DecidableRel G.Adj] (hC : IsCubic G) (hB : SimpleGraph.HasNoBridge G)
    (M1 : Cubic.Matching.PerfectMatchingEdges G)
    (h3_1 : ∀ (X : Finset V), Odd X.card → (SimpleGraph.edgeBoundary G X).card = 3 → crossingCard G M1.val X = 1)
    (cuts7 : Finset (Finset (Sym2 V)))
    (h_cuts7 : ∀ K ∈ cuts7, ∃ X : Finset V, Odd X.card ∧ (SimpleGraph.edgeBoundary G X).card = 7 ∧ SimpleGraph.edgeBoundary G X = K ∧ K ⊆ M1.val)
    (h_cuts7_all : ∀ X : Finset V, Odd X.card → (SimpleGraph.edgeBoundary G X).card = 7 → SimpleGraph.edgeBoundary G X ⊆ M1.val → SimpleGraph.edgeBoundary G X ∈ cuts7)
    (hb : cuts7.card ≤ 14) :
    ∃ M2 M3 : Cubic.Matching.PerfectMatchingEdges G,
      27 * (15 - cuts7.card) * covered3Card G M1 M2 M3 ≥ (315 - 22 * cuts7.card) * G.edgeFinset.card := by
  classical
  have hE_two_three : 2 * (G.edgeFinset.card : ℚ) = 3 * (Fintype.card V : ℚ) := by
    have h_deg := cubic_edge_count G hC
    exact_mod_cast h_deg
  have hOdd : OddBoundaryGeThree G := oddBoundaryGeThree_of_hasNoBridge G hC hB
  -- Rational distribution w on G
  let w := kknSecondWeight G M1
  have hw_frac := kknSecondWeight_is_fractional G hC hOdd M1 h3_1
  let D := Cubic.Matching.External.edmonds_rational_decomposition G w hw_frac
  let c : Sym2 V → ℚ := fun e => if e ∈ M1.val then 1 else 0
  have hc_nn : ∀ e ∈ G.edgeFinset, c e ≥ 0 := by
    intro e _; dsimp [c]; split_ifs <;> linarith
  let s : Finset (Sym2 V) → ℚ := fun _ => 7
  have hs : ∀ K ∈ cuts7, s K > 1 := by intro _ _; dsimp [s]; linarith
  have h_cuts_sub : ∀ K ∈ cuts7, K ⊆ G.edgeFinset := by
    intro K hK
    obtain ⟨X, _, _, rfl, _⟩ := h_cuts7 K hK
    exact Finset.filter_subset _ _
  have h_cuts_ge1 : ∀ K ∈ cuts7, ∀ M : Cubic.Matching.PerfectMatchingEdges G, ((M.val ∩ K).card : ℚ) ≥ 1 := by
    intro K hK M
    obtain ⟨X, hX_odd, _, rfl, _⟩ := h_cuts7 K hK
    have h_odd_cross := crossingCard_pos_of_odd G M X hX_odd
    exact_mod_cast h_odd_cross
  let Theta : ℚ := (cuts7.card : ℚ) / 15
  have hTheta : Theta = ∑ K ∈ cuts7, (((∑ e ∈ K, w e) - 1) / (s K - 1)) := by
    dsimp [Theta]
    have h_term : ∀ K ∈ cuts7, (((∑ e ∈ K, w e) - 1) / (s K - 1)) = 1 / 15 := by
      intro K hK
      obtain ⟨X, _, hX7, rfl, hK_sub⟩ := h_cuts7 K hK
      dsimp [s]
      have hw_K : (∑ e ∈ (SimpleGraph.edgeBoundary G X), w e) = 7 / 5 := by
        have h_eq : (∑ e ∈ SimpleGraph.edgeBoundary G X, w e) = ∑ _e ∈ SimpleGraph.edgeBoundary G X, (1 / 5 : ℚ) := by
          apply Finset.sum_congr rfl
          intro e he
          have heM1 : e ∈ M1.val := hK_sub he
          dsimp [w, kknSecondWeight]
          rw [ite_eq_left heM1]
        rw [h_eq, Finset.sum_const, nsmul_eq_mul, hX7]
        ring
      rw [hw_K]
      ring
    calc Theta = ∑ _K ∈ cuts7, (1 / 15 : ℚ) := by
          dsimp [Theta]
          rw [Finset.sum_const, nsmul_eq_mul]
          ring
      _ = ∑ K ∈ cuts7, (((∑ e ∈ K, w e) - 1) / (s K - 1)) := by
          apply Finset.sum_congr rfl
          intro K hK; rw [h_term K hK]
  have hTheta_lt : Theta < 1 := by
    dsimp [Theta]
    have : (cuts7.card : ℚ) ≤ 14 := by exact_mod_cast hb
    linarith
  obtain ⟨M2, hM2_pos, hM2_cuts, hM2_cost⟩ :=
    near_tight_cut_avoidance G w D cuts7 h_cuts_sub s hs h_cuts_ge1 Theta hTheta hTheta_lt c hc_nn
  have h_cost_M2 : (∑ e ∈ M2.val, c e) = ((M1.val ∩ M2.val).card : ℚ) := by
    dsimp [c]
    have h_eq : (∑ e ∈ M2.val, if e ∈ M1.val then (1 : ℚ) else 0) =
        ∑ e ∈ M2.val ∩ M1.val, (1 : ℚ) := by
      rw [← Finset.sum_filter]
      apply Finset.sum_congr
      ext e; simp only [mem_filter, mem_inter]; tauto
    rw [h_eq, Finset.sum_const, nsmul_eq_mul, mul_one, Finset.inter_comm]
  have h_cost_avg : (∑ e ∈ G.edgeFinset, c e * w e) = (Fintype.card V : ℚ) / 10 := by
    dsimp [w, c, kknSecondWeight]
    have h_term : ∀ e ∈ G.edgeFinset,
        (if e ∈ M1.val then (1 : ℚ) else 0) *
        (if e ∈ M1.val then 1 / 5 else if e ∈ G.edgeFinset then 2 / 5 else 0) = (if e ∈ M1.val then (1 / 5 : ℚ) else 0) := by
      intro e _he
      by_cases heM1 : e ∈ M1.val
      · simp only [ite_eq_left heM1, one_mul]
      · simp only [ite_eq_right heM1, zero_mul]
    have h_sum : (∑ e ∈ G.edgeFinset,
        (if e ∈ M1.val then (1 : ℚ) else 0) *
        (if e ∈ M1.val then 1 / 5 else if e ∈ G.edgeFinset then 2 / 5 else 0)) = ∑ e ∈ G.edgeFinset, (if e ∈ M1.val then (1 / 5 : ℚ) else 0) :=
      Finset.sum_congr rfl h_term
    rw [h_sum, ← Finset.sum_filter]
    have h_filt : G.edgeFinset.filter (fun e => e ∈ M1.val) = M1.val := by
      ext e; simp only [mem_filter]; constructor; rintro ⟨_, heM1⟩; exact heM1; intro heM1; exact ⟨M1.property.1 heM1, heM1⟩
    rw [h_filt, Finset.sum_const, nsmul_eq_mul]
    have hM1_card := matching_card_eq G M1
    have h_q : (M1.val.card : ℚ) = (Fintype.card V : ℚ) / 2 := by
      have : (2 : ℚ) * (M1.val.card : ℚ) = (Fintype.card V : ℚ) := by exact_mod_cast hM1_card
      linarith
    rw [h_q]
    ring
  rw [h_cost_M2, h_cost_avg] at hM2_cost
  have h_q_bound : (15 - (cuts7.card : ℚ)) * ((M1.val ∩ M2.val).card : ℚ) ≤ (G.edgeFinset.card : ℚ) := by
    have h_th : 1 - Theta = (15 - (cuts7.card : ℚ)) / 15 := by
      dsimp [Theta]; ring
    rw [h_th] at hM2_cost
    linarith [hM2_cost, hE_two_three]
  have hM2_3 : ∀ Y : Finset V, Odd Y.card → (SimpleGraph.edgeBoundary G Y).card = 3 → crossingCard G M2.val Y = 1 := by
    intro Y hY_odd hY3
    have hwY : (∑ e ∈ (SimpleGraph.edgeBoundary G Y), w e) = 1 := by
      have hM1_cross : crossingCard G M1.val Y = 1 := h3_1 Y hY_odd hY3
      have h_part : SimpleGraph.edgeBoundary G Y = (SimpleGraph.edgeBoundary G Y ∩ M1.val) ∪ (SimpleGraph.edgeBoundary G Y \ M1.val) := by
        ext e; simp only [mem_union, mem_inter, mem_sdiff]; tauto
      have hd : Disjoint (SimpleGraph.edgeBoundary G Y ∩ M1.val) (SimpleGraph.edgeBoundary G Y \ M1.val) := by
        rw [Finset.disjoint_left]
        intro a ha1 ha2
        simp only [mem_inter] at ha1
        simp only [mem_sdiff] at ha2
        exact ha2.2 ha1.2
      rw [h_part, Finset.sum_union hd]
      have h1 : (∑ e ∈ SimpleGraph.edgeBoundary G Y ∩ M1.val, w e) = ∑ _e ∈ SimpleGraph.edgeBoundary G Y ∩ M1.val, (1 / 5 : ℚ) := by
        apply Finset.sum_congr rfl; intro e he
        dsimp [w, kknSecondWeight]; rw [ite_eq_left (mem_inter.mp he).2]
      have h2 : (∑ e ∈ SimpleGraph.edgeBoundary G Y \ M1.val, w e) = ∑ _e ∈ SimpleGraph.edgeBoundary G Y \ M1.val, (2 / 5 : ℚ) := by
        apply Finset.sum_congr rfl; intro e he
        have heG : e ∈ G.edgeFinset := (mem_filter.mp (mem_sdiff.mp he).1).1
        have heM1 : e ∉ M1.val := (mem_sdiff.mp he).2
        dsimp [w, kknSecondWeight]; rw [ite_eq_right heM1, ite_eq_left heG]
      rw [h1, h2, Finset.sum_const, Finset.sum_const, nsmul_eq_mul, nsmul_eq_mul]
      have h_card1 : (SimpleGraph.edgeBoundary G Y ∩ M1.val).card = 1 := by
        dsimp [crossingCard] at hM1_cross
        rw [Finset.inter_comm] at hM1_cross
        exact hM1_cross
      have h_card2 : (SimpleGraph.edgeBoundary G Y \ M1.val).card = 2 := by
        have : SimpleGraph.edgeBoundary G Y ∩ M1.val ⊆ SimpleGraph.edgeBoundary G Y := Finset.inter_subset_left
        have h_diff : (SimpleGraph.edgeBoundary G Y \ (SimpleGraph.edgeBoundary G Y ∩ M1.val)).card =
            (SimpleGraph.edgeBoundary G Y).card - (SimpleGraph.edgeBoundary G Y ∩ M1.val).card := by
          rw [Finset.card_sdiff, Finset.inter_eq_left.mpr this]
        have h_sdiff_eq : SimpleGraph.edgeBoundary G Y \ (SimpleGraph.edgeBoundary G Y ∩ M1.val) = SimpleGraph.edgeBoundary G Y \ M1.val := by
          ext e; simp only [mem_sdiff, mem_inter]; tauto
        rw [h_sdiff_eq] at h_diff
        rw [h_diff, hY3, h_card1]
      rw [h_card1, h_card2]
      push_cast; ring
    have h_ge1 : ∀ M : Cubic.Matching.PerfectMatchingEdges G, ((M.val ∩ SimpleGraph.edgeBoundary G Y).card : ℚ) ≥ 1 := by
      intro M
      exact_mod_cast (crossingCard_pos_of_odd G M Y hY_odd)
    have h_tight := support_matching_tight_cut_eq_one G w D (SimpleGraph.edgeBoundary G Y) (Finset.filter_subset _ _) hwY
      h_ge1 M2 hM2_pos
    dsimp [crossingCard]
    exact_mod_cast h_tight
  have hM2_5 : ∀ Y : Finset V, Odd Y.card → (SimpleGraph.edgeBoundary G Y).card = 5 → SimpleGraph.edgeBoundary G Y ⊆ M1.val → crossingCard G M2.val Y = 1 := by
    intro Y hY_odd hY5 hY_sub
    have hwY : (∑ e ∈ (SimpleGraph.edgeBoundary G Y), w e) = 1 := by
      have h_eq : (∑ e ∈ SimpleGraph.edgeBoundary G Y, w e) = ∑ _e ∈ SimpleGraph.edgeBoundary G Y, (1 / 5 : ℚ) := by
        apply Finset.sum_congr rfl; intro e he
        dsimp [w, kknSecondWeight]; rw [ite_eq_left (hY_sub he)]
      rw [h_eq, Finset.sum_const, nsmul_eq_mul, hY5]
      push_cast; ring
    have h_ge1 : ∀ M : Cubic.Matching.PerfectMatchingEdges G, ((M.val ∩ SimpleGraph.edgeBoundary G Y).card : ℚ) ≥ 1 := by
      intro M
      exact_mod_cast (crossingCard_pos_of_odd G M Y hY_odd)
    have h_tight := support_matching_tight_cut_eq_one G w D (SimpleGraph.edgeBoundary G Y) (Finset.filter_subset _ _) hwY
      h_ge1 M2 hM2_pos
    dsimp [crossingCard]
    exact_mod_cast h_tight
  have h_no7 : ∀ X : Finset V, Odd X.card → (SimpleGraph.edgeBoundary G X).card = 7 → ¬(SimpleGraph.edgeBoundary G X ⊆ M1.val ∩ M2.val) := by
    intro X hX_odd hX7 h_sub
    have hX_sub1 : SimpleGraph.edgeBoundary G X ⊆ M1.val := fun e he => (Finset.mem_inter.mp (h_sub he)).1
    have hX_in : SimpleGraph.edgeBoundary G X ∈ cuts7 := h_cuts7_all X hX_odd hX7 hX_sub1
    have h_lt := hM2_cuts (SimpleGraph.edgeBoundary G X) hX_in
    dsimp [s] at h_lt
    have h_card_inter : ((M2.val ∩ SimpleGraph.edgeBoundary G X).card : ℚ) = 7 := by
      have : SimpleGraph.edgeBoundary G X ⊆ M2.val := fun e he => (Finset.mem_inter.mp (h_sub he)).2
      have h_eq : M2.val ∩ SimpleGraph.edgeBoundary G X = SimpleGraph.edgeBoundary G X := Finset.inter_eq_right.mpr this
      rw [h_eq, hX7]; push_cast; rfl
    linarith
  obtain ⟨M3, hM3_cov⟩ := coverRemainder_fourNinths G hC hOdd M1 M2 h3_1 hM2_3 hM2_5 h_no7
  refine ⟨M2, M3, ?_⟩
  have h_nine_nat : 9 * covered3Card G M1 M2 M3 ≥ 5 * matchingUnionCard G M1 M2 + 4 * G.edgeFinset.card := by
    have h_sub_le : matchingUnionCard G M1 M2 ≤ G.edgeFinset.card := by
      dsimp [matchingUnionCard]
      have h_sub : M1.val ∪ M2.val ⊆ G.edgeFinset := by
        intro e he; simp only [mem_union] at he; rcases he with he1 | he2; exact M1.property.1 he1; exact M2.property.1 he2
      exact card_le_card h_sub
    have h_sub_cast : (((G.edgeFinset.card - matchingUnionCard G M1 M2 : ℕ) : ℚ)) =
        (G.edgeFinset.card : ℚ) - (matchingUnionCard G M1 M2 : ℚ) := Nat.cast_sub h_sub_le
    rw [h_sub_cast] at hM3_cov
    have h_cov_cast : 9 * (covered3Card G M1 M2 M3 : ℚ) ≥
        5 * (matchingUnionCard G M1 M2 : ℚ) + 4 * (G.edgeFinset.card : ℚ) := by
      linarith [hM3_cov]
    exact_mod_cast h_cov_cast
  have h_q_nat : (15 - cuts7.card) * (M1.val ∩ M2.val).card ≤ G.edgeFinset.card := by
    have h_b15 : cuts7.card ≤ 15 := by omega
    have h_sub_cast : ((15 - cuts7.card : ℕ) : ℚ) = 15 - (cuts7.card : ℚ) := Nat.cast_sub h_b15
    rw [← h_sub_cast] at h_q_bound
    exact_mod_cast h_q_bound
  have h_union_nat : matchingUnionCard G M1 M2 + (M1.val ∩ M2.val).card = Fintype.card V := by
    have h_u := union_inter_card G M1 M2
    dsimp [matchingInterCard] at h_u
    exact h_u
  have h_e_nat : 2 * G.edgeFinset.card = 3 * Fintype.card V := cubic_edge_count G hC
  exact few_seven_linear_arithmetic (Fintype.card V) G.edgeFinset.card (matchingUnionCard G M1 M2)
    (M1.val ∩ M2.val).card (covered3Card G M1 M2 M3) cuts7.card h_e_nat h_union_nat h_nine_nat h_q_nat hb

/-- Theorem 3B (thm:fewseven, few full seven-cuts bound):
    If M1 contains b <= 14 full 7-cuts, then there exist M2, M3 covering
    27 * (15 - b) * covered3Card >= (315 - 22 * b) * |E(G)|. -/
theorem few_seven_cuts_bound
    (G : SimpleGraph V) [DecidableRel G.Adj] (hC : IsCubic G) (hB : SimpleGraph.HasNoBridge G)
    (M1 : Cubic.Matching.PerfectMatchingEdges G)
    (h3_1 : ∀ (X : Finset V), Odd X.card → (SimpleGraph.edgeBoundary G X).card = 3 → crossingCard G M1.val X = 1)
    (cuts7 : Finset (Finset (Sym2 V)))
    (h_cuts7 : ∀ K ∈ cuts7, ∃ X : Finset V, Odd X.card ∧ (SimpleGraph.edgeBoundary G X).card = 7 ∧ SimpleGraph.edgeBoundary G X = K ∧ K ⊆ M1.val)
    (h_cuts7_all : ∀ X : Finset V, Odd X.card → (SimpleGraph.edgeBoundary G X).card = 7 → SimpleGraph.edgeBoundary G X ⊆ M1.val → SimpleGraph.edgeBoundary G X ∈ cuts7)
    (hb : cuts7.card ≤ 14) :
    ∃ M2 M3 : Cubic.Matching.PerfectMatchingEdges G,
      27 * (15 - cuts7.card) * covered3Card G M1 M2 M3 ≥ (315 - 22 * cuts7.card) * G.edgeFinset.card :=
  few_seven_second_matching_selection G hC hB M1 h3_1 cuts7 h_cuts7 h_cuts7_all hb

/-- Theorem 3B: Strict improvement over 27/35 when b <= 2. -/
theorem few_seven_strict_improvement
    (G : SimpleGraph V) [DecidableRel G.Adj] (hC : IsCubic G) (hB : SimpleGraph.HasNoBridge G)
    (M1 : Cubic.Matching.PerfectMatchingEdges G)
    (h3_1 : ∀ (X : Finset V), Odd X.card → (SimpleGraph.edgeBoundary G X).card = 3 → crossingCard G M1.val X = 1)
    (cuts7 : Finset (Finset (Sym2 V)))
    (h_cuts7 : ∀ K ∈ cuts7, ∃ X : Finset V, Odd X.card ∧ (SimpleGraph.edgeBoundary G X).card = 7 ∧ SimpleGraph.edgeBoundary G X = K ∧ K ⊆ M1.val)
    (h_cuts7_all : ∀ X : Finset V, Odd X.card → (SimpleGraph.edgeBoundary G X).card = 7 → SimpleGraph.edgeBoundary G X ⊆ M1.val → SimpleGraph.edgeBoundary G X ∈ cuts7)
    (hb : cuts7.card ≤ 2)
    (hE_pos : G.edgeFinset.card > 0) :
    ∃ M2 M3 : Cubic.Matching.PerfectMatchingEdges G,
      35 * (27 * (15 - cuts7.card) * covered3Card G M1 M2 M3) >
        27 * (27 * (15 - cuts7.card)) * G.edgeFinset.card := by
  have hb14 : cuts7.card ≤ 14 := by omega
  obtain ⟨M2, M3, h_cov⟩ := few_seven_cuts_bound G hC hB M1 h3_1 cuts7 h_cuts7 h_cuts7_all hb14
  have h_arith := few_seven_strict_improvement_arithmetic cuts7.card hb
  refine ⟨M2, M3, ?_⟩
  nlinarith [h_cov, h_arith]

/-- Canonical-cut wrapper around the conditional few-seven theorem:
    If M1 has b = (fullOddCutsContained G M1 7).card <= 14, then M2, M3 exist. -/
theorem few_seven_canonical_bound
    (G : SimpleGraph V) [DecidableRel G.Adj] (hC : IsCubic G) (hB : SimpleGraph.HasNoBridge G)
    (M1 : Cubic.Matching.PerfectMatchingEdges G)
    (h3_1 : ∀ (X : Finset V), Odd X.card → (SimpleGraph.edgeBoundary G X).card = 3 → crossingCard G M1.val X = 1)
    (hb : (fullOddCutsContained G M1 7).card ≤ 14) :
    let b := (fullOddCutsContained G M1 7).card
    ∃ M2 M3 : Cubic.Matching.PerfectMatchingEdges G,
      27 * (15 - b) * covered3Card G M1 M2 M3 ≥ (315 - 22 * b) * G.edgeFinset.card := by
  let cuts7 := fullOddCutsContained G M1 7
  have h_cuts7 : ∀ K ∈ cuts7, ∃ X : Finset V, Odd X.card ∧ (SimpleGraph.edgeBoundary G X).card = 7 ∧ SimpleGraph.edgeBoundary G X = K ∧ K ⊆ M1.val := by
    intro K hK; exact (mem_fullOddCutsContained_iff G M1 7 K).mp hK
  have h_cuts7_all : ∀ X : Finset V, Odd X.card → (SimpleGraph.edgeBoundary G X).card = 7 → SimpleGraph.edgeBoundary G X ⊆ M1.val → SimpleGraph.edgeBoundary G X ∈ cuts7 := by
    intro X hX_odd hX7 hX_sub
    exact (mem_fullOddCutsContained_iff G M1 7 (SimpleGraph.edgeBoundary G X)).mpr ⟨X, hX_odd, hX7, rfl, hX_sub⟩
  exact few_seven_cuts_bound G hC hB M1 h3_1 cuts7 h_cuts7 h_cuts7_all hb

end SnarkBounds
