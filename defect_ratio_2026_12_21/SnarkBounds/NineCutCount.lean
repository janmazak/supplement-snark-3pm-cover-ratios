module

public import SnarkBounds.MatchingFamilies
public import SnarkBounds.CutAvoidance
public import SnarkBounds.Arithmetic
public import SnarkBounds.NoCyclicFive
public import SnarkBounds.Order124
public import SnarkBounds.StructuralBoundary
public import Cubic.Matching.External.Edmonds
public import Cubic.Basic

@[expose] public section


namespace SnarkBounds

open SimpleGraph Finset

variable {V : Type*} [Fintype V] [DecidableEq V]

-- Work Package 3C: Nine-cut-count refinement (thm:ninecutcount).

/-- Selection of M2 avoiding b <= 27 full 9-cuts with bounded conditioned overlap (28 - b) * q <= 2 * n. -/
theorem nine_cut_second_matching_selection
    (G : SimpleGraph V) [DecidableRel G.Adj] (hC : IsCubic G) (hB : SimpleGraph.HasNoBridge G)
    (hFive : FiveBoundaryMatchingBound G)
    (M1 : Cubic.Matching.PerfectMatchingEdges G)
    (h3_1 : ∀ (X : Finset V), Odd X.card → (SimpleGraph.edgeBoundary G X).card = 3 → crossingCard G M1.val X = 1)
    (cuts9 : Finset (Finset (Sym2 V)))
    (h_cuts9 : ∀ K ∈ cuts9, ∃ X : Finset V, Odd X.card ∧ (SimpleGraph.edgeBoundary G X).card = 9 ∧ SimpleGraph.edgeBoundary G X = K ∧ K ⊆ M1.val)
    (h_cuts9_all : ∀ X : Finset V, Odd X.card → (SimpleGraph.edgeBoundary G X).card = 9 → SimpleGraph.edgeBoundary G X ⊆ M1.val → SimpleGraph.edgeBoundary G X ∈ cuts9)
    (hb : cuts9.card ≤ 27) :
    ∃ M2 M3 : Cubic.Matching.PerfectMatchingEdges G,
      (308 - 11 * cuts9.card) * covered3Card G M1 M2 M3 ≥ (244 - 9 * cuts9.card) * G.edgeFinset.card := by
  classical
  have hE_two_three : 2 * (G.edgeFinset.card : ℚ) = 3 * (Fintype.card V : ℚ) := by
    have h_deg := cubic_edge_count G hC
    exact_mod_cast h_deg
  have hOdd : OddBoundaryGeThree G := oddBoundaryGeThree_of_hasNoBridge G hC hB
  -- Rational distribution w on G: noCyclicFiveWeight2 (1/7, 3/7)
  let w := noCyclicFiveWeight2 G M1
  have hw_frac := noCyclicFiveWeight2_is_fractional G hC hOdd hFive M1 h3_1
  let D := Cubic.Matching.External.edmonds_rational_decomposition G w hw_frac
  let c : Sym2 V → ℚ := fun e => if e ∈ M1.val then 1 else 0
  have hc_nn : ∀ e ∈ G.edgeFinset, c e ≥ 0 := by
    intro e _; dsimp [c]; split_ifs <;> linarith
  let s : Finset (Sym2 V) → ℚ := fun _ => 9
  have hs : ∀ K ∈ cuts9, s K > 1 := by intro _ _; dsimp [s]; linarith
  have h_cuts_sub : ∀ K ∈ cuts9, K ⊆ G.edgeFinset := by
    intro K hK
    obtain ⟨X, _, _, rfl, _⟩ := h_cuts9 K hK
    exact Finset.filter_subset _ _
  have h_cuts_ge1 : ∀ K ∈ cuts9, ∀ M : Cubic.Matching.PerfectMatchingEdges G, ((M.val ∩ K).card : ℚ) ≥ 1 := by
    intro K hK M
    obtain ⟨X, hX_odd, _, rfl, _⟩ := h_cuts9 K hK
    have h_odd_cross := crossingCard_pos_of_odd G M X hX_odd
    exact_mod_cast h_odd_cross
  let Theta : ℚ := (cuts9.card : ℚ) / 28
  have hTheta : Theta = ∑ K ∈ cuts9, (((∑ e ∈ K, w e) - 1) / (s K - 1)) := by
    dsimp [Theta]
    have h_term : ∀ K ∈ cuts9, (((∑ e ∈ K, w e) - 1) / (s K - 1)) = 1 / 28 := by
      intro K hK
      obtain ⟨X, _, hX9, rfl, hK_sub⟩ := h_cuts9 K hK
      dsimp [s]
      have hw_K : (∑ e ∈ (SimpleGraph.edgeBoundary G X), w e) = 9 / 7 := by
        have h_eq : (∑ e ∈ SimpleGraph.edgeBoundary G X, w e) = ∑ _e ∈ SimpleGraph.edgeBoundary G X, (1 / 7 : ℚ) := by
          apply Finset.sum_congr rfl
          intro e he
          have heM1 : e ∈ M1.val := hK_sub he
          dsimp [w, noCyclicFiveWeight2]
          rw [ite_eq_left heM1]
        rw [h_eq, Finset.sum_const, nsmul_eq_mul, hX9]
        ring
      rw [hw_K]
      ring
    calc Theta = ∑ _K ∈ cuts9, (1 / 28 : ℚ) := by
          dsimp [Theta]
          rw [Finset.sum_const, nsmul_eq_mul]
          ring
      _ = ∑ K ∈ cuts9, (((∑ e ∈ K, w e) - 1) / (s K - 1)) := by
          apply Finset.sum_congr rfl
          intro K hK; rw [h_term K hK]
  have hTheta_lt : Theta < 1 := by
    dsimp [Theta]
    have : (cuts9.card : ℚ) ≤ 27 := by exact_mod_cast hb
    linarith
  obtain ⟨M2, hM2_pos, hM2_cuts, hM2_cost⟩ :=
    near_tight_cut_avoidance G w D cuts9 h_cuts_sub s hs h_cuts_ge1 Theta hTheta hTheta_lt c hc_nn
  have h_cost_M2 : (∑ e ∈ M2.val, c e) = ((M1.val ∩ M2.val).card : ℚ) := by
    dsimp [c]
    have h_eq : (∑ e ∈ M2.val, if e ∈ M1.val then (1 : ℚ) else 0) =
        ∑ e ∈ M2.val ∩ M1.val, (1 : ℚ) := by
      rw [← Finset.sum_filter]
      apply Finset.sum_congr
      ext e; simp only [mem_filter, mem_inter]; tauto
    rw [h_eq, Finset.sum_const, nsmul_eq_mul, mul_one, Finset.inter_comm]
  have h_cost_avg : (∑ e ∈ G.edgeFinset, c e * w e) = (Fintype.card V : ℚ) / 14 := by
    dsimp [w, c, noCyclicFiveWeight2]
    have h_term : ∀ e ∈ G.edgeFinset,
        (if e ∈ M1.val then (1 : ℚ) else 0) *
        (if e ∈ M1.val then 1 / 7 else if e ∈ G.edgeFinset then 3 / 7 else 0) = (if e ∈ M1.val then (1 / 7 : ℚ) else 0) := by
      intro e _he
      by_cases heM1 : e ∈ M1.val
      · simp only [ite_eq_left heM1, one_mul]
      · simp only [ite_eq_right heM1, zero_mul]
    have h_sum : (∑ e ∈ G.edgeFinset,
        (if e ∈ M1.val then (1 : ℚ) else 0) *
        (if e ∈ M1.val then 1 / 7 else if e ∈ G.edgeFinset then 3 / 7 else 0)) = ∑ e ∈ G.edgeFinset, (if e ∈ M1.val then (1 / 7 : ℚ) else 0) :=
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
  have h_q_bound : (28 - (cuts9.card : ℚ)) * ((M1.val ∩ M2.val).card : ℚ) ≤ 2 * (Fintype.card V : ℚ) := by
    have h_th : 1 - Theta = (28 - (cuts9.card : ℚ)) / 28 := by
      dsimp [Theta]; ring
    rw [h_th] at hM2_cost
    linarith [hM2_cost]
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
      have h1 : (∑ e ∈ SimpleGraph.edgeBoundary G Y ∩ M1.val, w e) = ∑ _e ∈ SimpleGraph.edgeBoundary G Y ∩ M1.val, (1 / 7 : ℚ) := by
        apply Finset.sum_congr rfl; intro e he
        dsimp [w, noCyclicFiveWeight2]; rw [ite_eq_left (mem_inter.mp he).2]
      have h2 : (∑ e ∈ SimpleGraph.edgeBoundary G Y \ M1.val, w e) = ∑ _e ∈ SimpleGraph.edgeBoundary G Y \ M1.val, (3 / 7 : ℚ) := by
        apply Finset.sum_congr rfl; intro e he
        have heG : e ∈ G.edgeFinset := (mem_filter.mp (mem_sdiff.mp he).1).1
        have heM1 : e ∉ M1.val := (mem_sdiff.mp he).2
        dsimp [w, noCyclicFiveWeight2]; rw [ite_eq_right heM1, ite_eq_left heG]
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
  have hM1_5 : ∀ X : Finset V, Odd X.card → (SimpleGraph.edgeBoundary G X).card = 5 → crossingCard G M1.val X ≤ 3 := by
    intro X hX h5; exact hFive M1 X hX h5
  have hM2_5 : ∀ X : Finset V, Odd X.card → (SimpleGraph.edgeBoundary G X).card = 5 → crossingCard G M2.val X ≤ 3 := by
    intro X hX h5; exact hFive M2 X hX h5
  have hM2_7 : ∀ Y : Finset V, Odd Y.card → (SimpleGraph.edgeBoundary G Y).card = 7 → SimpleGraph.edgeBoundary G Y ⊆ M1.val → crossingCard G M2.val Y ≤ 3 := by
    intro Y hY_odd hY7 hY_sub
    have hwY : (∑ e ∈ (SimpleGraph.edgeBoundary G Y), w e) = 1 := by
      have h_eq : (∑ e ∈ SimpleGraph.edgeBoundary G Y, w e) = ∑ _e ∈ SimpleGraph.edgeBoundary G Y, (1 / 7 : ℚ) := by
        apply Finset.sum_congr rfl; intro e he
        dsimp [w, noCyclicFiveWeight2]; rw [ite_eq_left (hY_sub he)]
      rw [h_eq, Finset.sum_const, nsmul_eq_mul, hY7]
      push_cast; ring
    have h_ge1 : ∀ M : Cubic.Matching.PerfectMatchingEdges G, ((M.val ∩ SimpleGraph.edgeBoundary G Y).card : ℚ) ≥ 1 := by
      intro M
      exact_mod_cast (crossingCard_pos_of_odd G M Y hY_odd)
    have h_tight := support_matching_tight_cut_eq_one G w D (SimpleGraph.edgeBoundary G Y) (Finset.filter_subset _ _) hwY
      h_ge1 M2 hM2_pos
    have h_one : crossingCard G M2.val Y = 1 := by
      dsimp [crossingCard]
      exact_mod_cast h_tight
    omega
  have h_no9 : ∀ X : Finset V, Odd X.card → (SimpleGraph.edgeBoundary G X).card = 9 → ¬(SimpleGraph.edgeBoundary G X ⊆ M1.val ∩ M2.val) := by
    intro X hX_odd hX9 h_sub
    have hX_sub1 : SimpleGraph.edgeBoundary G X ⊆ M1.val := fun e he => (Finset.mem_inter.mp (h_sub he)).1
    have hX_in : SimpleGraph.edgeBoundary G X ∈ cuts9 := h_cuts9_all X hX_odd hX9 hX_sub1
    have h_lt := hM2_cuts (SimpleGraph.edgeBoundary G X) hX_in
    dsimp [s] at h_lt
    have h_card_inter : ((M2.val ∩ SimpleGraph.edgeBoundary G X).card : ℚ) = 9 := by
      have : SimpleGraph.edgeBoundary G X ⊆ M2.val := fun e he => (Finset.mem_inter.mp (h_sub he)).2
      have h_eq : M2.val ∩ SimpleGraph.edgeBoundary G X = SimpleGraph.edgeBoundary G X := Finset.inter_eq_right.mpr this
      rw [h_eq, hX9]; push_cast; rfl
    linarith
  obtain ⟨M3, h_eleven_nat⟩ := order124_extension G hC hOdd M1 M2 h3_1 hM2_3 hM1_5 hM2_5 hM2_7 h_no9
  refine ⟨M2, M3, ?_⟩
  have h_q_nat : (28 - cuts9.card) * (M1.val ∩ M2.val).card ≤ 2 * Fintype.card V := by
    have h_b28 : cuts9.card ≤ 28 := by omega
    have h_sub_cast : ((28 - cuts9.card : ℕ) : ℚ) = 28 - (cuts9.card : ℚ) := Nat.cast_sub h_b28
    rw [← h_sub_cast] at h_q_bound
    exact_mod_cast h_q_bound
  have h_union_nat : matchingUnionCard G M1 M2 + (M1.val ∩ M2.val).card = Fintype.card V := by
    have h_u := union_inter_card G M1 M2
    dsimp [matchingInterCard] at h_u
    exact h_u
  have h_e_nat : 2 * G.edgeFinset.card = 3 * Fintype.card V := cubic_edge_count G hC
  exact nine_cut_linear_arithmetic (Fintype.card V) G.edgeFinset.card (matchingUnionCard G M1 M2)
    (M1.val ∩ M2.val).card (covered3Card G M1 M2 M3) cuts9.card h_e_nat h_union_nat h_eleven_nat h_q_nat hb

/-- Theorem 3C (thm:ninecutcount, nine-cut-count refinement):
    Let G be a cyclically 6-edge-connected bridgeless cubic graph, let M1 be a perfect matching,
    and let cuts9 be the set of full 9-cuts in M1 with b = cuts9.card <= 27.
    Then (308 - 11 * b) * covered3Card >= (244 - 9 * b) * |E(G)|. -/
theorem nine_cut_count_refinement
    (G : SimpleGraph V) [DecidableRel G.Adj] (hC : IsCubic G) (hB : SimpleGraph.HasNoBridge G)
    (hFive : FiveBoundaryMatchingBound G)
    (M1 : Cubic.Matching.PerfectMatchingEdges G)
    (h3_1 : ∀ (X : Finset V), Odd X.card → (SimpleGraph.edgeBoundary G X).card = 3 → crossingCard G M1.val X = 1)
    (cuts9 : Finset (Finset (Sym2 V)))
    (h_cuts9 : ∀ K ∈ cuts9, ∃ X : Finset V, Odd X.card ∧ (SimpleGraph.edgeBoundary G X).card = 9 ∧ SimpleGraph.edgeBoundary G X = K ∧ K ⊆ M1.val)
    (h_cuts9_all : ∀ X : Finset V, Odd X.card → (SimpleGraph.edgeBoundary G X).card = 9 → SimpleGraph.edgeBoundary G X ⊆ M1.val → SimpleGraph.edgeBoundary G X ∈ cuts9)
    (hb : cuts9.card ≤ 27) :
    ∃ M2 M3 : Cubic.Matching.PerfectMatchingEdges G,
      (308 - 11 * cuts9.card) * covered3Card G M1 M2 M3 ≥ (244 - 9 * cuts9.card) * G.edgeFinset.card :=
  nine_cut_second_matching_selection G hC hB hFive M1 h3_1 cuts9 h_cuts9 h_cuts9_all hb

/-- Theorem 3C: Specialization for b = 0 gives 77 * covered3Card >= 61 * |E(G)|. -/
theorem nine_cut_count_b0
    (G : SimpleGraph V) [DecidableRel G.Adj] (hC : IsCubic G) (hB : SimpleGraph.HasNoBridge G)
    (hFive : FiveBoundaryMatchingBound G)
    (M1 : Cubic.Matching.PerfectMatchingEdges G)
    (h3_1 : ∀ (X : Finset V), Odd X.card → (SimpleGraph.edgeBoundary G X).card = 3 → crossingCard G M1.val X = 1)
    (cuts9 : Finset (Finset (Sym2 V)))
    (h_cuts9 : ∀ K ∈ cuts9, ∃ X : Finset V, Odd X.card ∧ (SimpleGraph.edgeBoundary G X).card = 9 ∧ SimpleGraph.edgeBoundary G X = K ∧ K ⊆ M1.val)
    (h_cuts9_all : ∀ X : Finset V, Odd X.card → (SimpleGraph.edgeBoundary G X).card = 9 → SimpleGraph.edgeBoundary G X ⊆ M1.val → SimpleGraph.edgeBoundary G X ∈ cuts9)
    (hb0 : cuts9.card = 0) :
    ∃ M2 M3 : Cubic.Matching.PerfectMatchingEdges G,
      77 * covered3Card G M1 M2 M3 ≥ 61 * G.edgeFinset.card := by
  have hb27 : cuts9.card ≤ 27 := by omega
  obtain ⟨M2, M3, h_cov⟩ := nine_cut_count_refinement G hC hB hFive M1 h3_1 cuts9 h_cuts9 h_cuts9_all hb27
  rw [hb0] at h_cov
  refine ⟨M2, M3, ?_⟩
  exact nine_cut_count_b0_arithmetic (covered3Card G M1 M2 M3) G.edgeFinset.card h_cov

/-- Theorem 3C: Specialization for b = 1 gives 297 * covered3Card >= 235 * |E(G)|. -/
theorem nine_cut_count_b1
    (G : SimpleGraph V) [DecidableRel G.Adj] (hC : IsCubic G) (hB : SimpleGraph.HasNoBridge G)
    (hFive : FiveBoundaryMatchingBound G)
    (M1 : Cubic.Matching.PerfectMatchingEdges G)
    (h3_1 : ∀ (X : Finset V), Odd X.card → (SimpleGraph.edgeBoundary G X).card = 3 → crossingCard G M1.val X = 1)
    (cuts9 : Finset (Finset (Sym2 V)))
    (h_cuts9 : ∀ K ∈ cuts9, ∃ X : Finset V, Odd X.card ∧ (SimpleGraph.edgeBoundary G X).card = 9 ∧ SimpleGraph.edgeBoundary G X = K ∧ K ⊆ M1.val)
    (h_cuts9_all : ∀ X : Finset V, Odd X.card → (SimpleGraph.edgeBoundary G X).card = 9 → SimpleGraph.edgeBoundary G X ⊆ M1.val → SimpleGraph.edgeBoundary G X ∈ cuts9)
    (hb1 : cuts9.card = 1) :
    ∃ M2 M3 : Cubic.Matching.PerfectMatchingEdges G,
      297 * covered3Card G M1 M2 M3 ≥ 235 * G.edgeFinset.card := by
  have hb27 : cuts9.card ≤ 27 := by omega
  obtain ⟨M2, M3, h_cov⟩ := nine_cut_count_refinement G hC hB hFive M1 h3_1 cuts9 h_cuts9 h_cuts9_all hb27
  rw [hb1] at h_cov
  refine ⟨M2, M3, h_cov⟩

/-- Theorem 3C: Specialization for b = 2 gives 286 * covered3Card >= 226 * |E(G)|. -/
theorem nine_cut_count_b2
    (G : SimpleGraph V) [DecidableRel G.Adj] (hC : IsCubic G) (hB : SimpleGraph.HasNoBridge G)
    (hFive : FiveBoundaryMatchingBound G)
    (M1 : Cubic.Matching.PerfectMatchingEdges G)
    (h3_1 : ∀ (X : Finset V), Odd X.card → (SimpleGraph.edgeBoundary G X).card = 3 → crossingCard G M1.val X = 1)
    (cuts9 : Finset (Finset (Sym2 V)))
    (h_cuts9 : ∀ K ∈ cuts9, ∃ X : Finset V, Odd X.card ∧ (SimpleGraph.edgeBoundary G X).card = 9 ∧ SimpleGraph.edgeBoundary G X = K ∧ K ⊆ M1.val)
    (h_cuts9_all : ∀ X : Finset V, Odd X.card → (SimpleGraph.edgeBoundary G X).card = 9 → SimpleGraph.edgeBoundary G X ⊆ M1.val → SimpleGraph.edgeBoundary G X ∈ cuts9)
    (hb2 : cuts9.card = 2) :
    ∃ M2 M3 : Cubic.Matching.PerfectMatchingEdges G,
      286 * covered3Card G M1 M2 M3 ≥ 226 * G.edgeFinset.card := by
  have hb27 : cuts9.card ≤ 27 := by omega
  obtain ⟨M2, M3, h_cov⟩ := nine_cut_count_refinement G hC hB hFive M1 h3_1 cuts9 h_cuts9 h_cuts9_all hb27
  rw [hb2] at h_cov
  refine ⟨M2, M3, h_cov⟩

/-- Theorem 3C: Specialization for b = 3 gives 275 * covered3Card >= 217 * |E(G)|. -/
theorem nine_cut_count_b3
    (G : SimpleGraph V) [DecidableRel G.Adj] (hC : IsCubic G) (hB : SimpleGraph.HasNoBridge G)
    (hFive : FiveBoundaryMatchingBound G)
    (M1 : Cubic.Matching.PerfectMatchingEdges G)
    (h3_1 : ∀ (X : Finset V), Odd X.card → (SimpleGraph.edgeBoundary G X).card = 3 → crossingCard G M1.val X = 1)
    (cuts9 : Finset (Finset (Sym2 V)))
    (h_cuts9 : ∀ K ∈ cuts9, ∃ X : Finset V, Odd X.card ∧ (SimpleGraph.edgeBoundary G X).card = 9 ∧ SimpleGraph.edgeBoundary G X = K ∧ K ⊆ M1.val)
    (h_cuts9_all : ∀ X : Finset V, Odd X.card → (SimpleGraph.edgeBoundary G X).card = 9 → SimpleGraph.edgeBoundary G X ⊆ M1.val → SimpleGraph.edgeBoundary G X ∈ cuts9)
    (hb3 : cuts9.card = 3) :
    ∃ M2 M3 : Cubic.Matching.PerfectMatchingEdges G,
      275 * covered3Card G M1 M2 M3 ≥ 217 * G.edgeFinset.card := by
  have hb27 : cuts9.card ≤ 27 := by omega
  obtain ⟨M2, M3, h_cov⟩ := nine_cut_count_refinement G hC hB hFive M1 h3_1 cuts9 h_cuts9 h_cuts9_all hb27
  rw [hb3] at h_cov
  refine ⟨M2, M3, h_cov⟩

/-- Theorem 3C: Strict improvement over 149/189 for any b <= 3. -/
theorem nine_cut_count_strict_improvement
    (G : SimpleGraph V) [DecidableRel G.Adj] (hC : IsCubic G) (hB : SimpleGraph.HasNoBridge G)
    (hFive : FiveBoundaryMatchingBound G)
    (M1 : Cubic.Matching.PerfectMatchingEdges G)
    (h3_1 : ∀ (X : Finset V), Odd X.card → (SimpleGraph.edgeBoundary G X).card = 3 → crossingCard G M1.val X = 1)
    (cuts9 : Finset (Finset (Sym2 V)))
    (h_cuts9 : ∀ K ∈ cuts9, ∃ X : Finset V, Odd X.card ∧ (SimpleGraph.edgeBoundary G X).card = 9 ∧ SimpleGraph.edgeBoundary G X = K ∧ K ⊆ M1.val)
    (h_cuts9_all : ∀ X : Finset V, Odd X.card → (SimpleGraph.edgeBoundary G X).card = 9 → SimpleGraph.edgeBoundary G X ⊆ M1.val → SimpleGraph.edgeBoundary G X ∈ cuts9)
    (hb : cuts9.card ≤ 3)
    (hE_pos : G.edgeFinset.card > 0) :
    ∃ M2 M3 : Cubic.Matching.PerfectMatchingEdges G,
      189 * ((308 - 11 * cuts9.card) * covered3Card G M1 M2 M3) >
        149 * (308 - 11 * cuts9.card) * G.edgeFinset.card := by
  have hb27 : cuts9.card ≤ 27 := by omega
  obtain ⟨M2, M3, h_cov⟩ := nine_cut_count_refinement G hC hB hFive M1 h3_1 cuts9 h_cuts9 h_cuts9_all hb27
  have h_arith := nine_cut_count_strict_improvement_arithmetic cuts9.card hb
  refine ⟨M2, M3, ?_⟩
  nlinarith [h_cov, h_arith]

/-- Canonical-cut wrapper around the conditional nine-cut refinement:
    If M1 has b = (fullOddCutsContained G M1 9).card <= 27, then M2, M3 exist. -/
theorem nine_cut_count_canonical_refinement
    (G : SimpleGraph V) [DecidableRel G.Adj] (hC : IsCubic G) (hB : SimpleGraph.HasNoBridge G)
    (hFive : FiveBoundaryMatchingBound G)
    (M1 : Cubic.Matching.PerfectMatchingEdges G)
    (h3_1 : ∀ (X : Finset V), Odd X.card → (SimpleGraph.edgeBoundary G X).card = 3 → crossingCard G M1.val X = 1)
    (hb : (fullOddCutsContained G M1 9).card ≤ 27) :
    let b := (fullOddCutsContained G M1 9).card
    ∃ M2 M3 : Cubic.Matching.PerfectMatchingEdges G,
      (308 - 11 * b) * covered3Card G M1 M2 M3 ≥ (244 - 9 * b) * G.edgeFinset.card := by
  let cuts9 := fullOddCutsContained G M1 9
  have h_cuts9 : ∀ K ∈ cuts9, ∃ X : Finset V, Odd X.card ∧ (SimpleGraph.edgeBoundary G X).card = 9 ∧ SimpleGraph.edgeBoundary G X = K ∧ K ⊆ M1.val := by
    intro K hK; exact (mem_fullOddCutsContained_iff G M1 9 K).mp hK
  have h_cuts9_all : ∀ X : Finset V, Odd X.card → (SimpleGraph.edgeBoundary G X).card = 9 → SimpleGraph.edgeBoundary G X ⊆ M1.val → SimpleGraph.edgeBoundary G X ∈ cuts9 := by
    intro X hX_odd hX9 hX_sub
    exact (mem_fullOddCutsContained_iff G M1 9 (SimpleGraph.edgeBoundary G X)).mpr ⟨X, hX_odd, hX9, rfl, hX_sub⟩
  exact nine_cut_count_refinement G hC hB hFive M1 h3_1 cuts9 h_cuts9 h_cuts9_all hb

end SnarkBounds
