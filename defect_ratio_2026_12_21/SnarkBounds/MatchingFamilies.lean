module

public import Mathlib.Data.Rat.Lemmas
public import Mathlib.Algebra.Order.Field.Rat
public import Mathlib.Data.Finset.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.Tauto
public import SnarkBounds.Basic
public import SnarkBounds.Boundary
public import SnarkBounds.FractionalMatching
public import SnarkBounds.EdmondsAxiom
public import SnarkBounds.Arithmetic
public import SnarkBounds.KKNPair
public import SnarkBounds.KKNThree
public import SnarkBounds.StructuralBoundary
public import Cubic.Matching.External.Edmonds
public import Cubic.Basic

@[expose] public section


open Finset SimpleGraph

namespace SnarkBounds

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- A family of k perfect matchings in G. -/
abbrev MatchingFamily (G : SimpleGraph V) [DecidableRel G.Adj] (k : ℕ) := Fin k → Cubic.Matching.PerfectMatchingEdges G

/-- The union of edges in a family of perfect matchings. -/
def familyUnion (G : SimpleGraph V) [DecidableRel G.Adj] (k : ℕ) (F : MatchingFamily G k) : Finset (Sym2 V) :=
  Finset.biUnion Finset.univ (fun i => (F i).val)

/-- The depth of an edge in a family of perfect matchings: how many matchings contain it. -/
def edgeDepth (G : SimpleGraph V) [DecidableRel G.Adj] (k : ℕ) (F : MatchingFamily G k) (e : Sym2 V) : ℕ :=
  (Finset.univ.filter (fun i => e ∈ (F i).val)).card

/-- The number of edges covered by a family of perfect matchings. -/
def coveredBy (G : SimpleGraph V) [DecidableRel G.Adj] (k : ℕ) (F : MatchingFamily G k) : ℕ :=
  (familyUnion G k F).card

/-- Nonempty instance for MatchingFamily when PerfectMatching G is nonempty. -/
instance instNonemptyMatchingFamily (G : SimpleGraph V) [DecidableRel G.Adj]
    [Nonempty (Cubic.Matching.PerfectMatchingEdges G)] (k : ℕ) : Nonempty (MatchingFamily G k) := by
  obtain ⟨M⟩ := (inferInstance : Nonempty (Cubic.Matching.PerfectMatchingEdges G))
  exact ⟨fun _ => M⟩

/-- Fintype instance for MatchingFamily. -/
noncomputable instance instFintypeMatchingFamily (G : SimpleGraph V) [DecidableRel G.Adj] (k : ℕ) :
    Fintype (MatchingFamily G k) := by
  exact Pi.instFintype

/-- The maximum number of edges covered by any family of k perfect matchings. -/
noncomputable def maxCovered (G : SimpleGraph V) [DecidableRel G.Adj] (k : ℕ) : ℕ :=
  Finset.univ.sup (fun (F : MatchingFamily G k) => coveredBy G k F)

/-- Any matching family covers at most maxCovered G k edges. -/
lemma coveredBy_le_maxCovered (G : SimpleGraph V) [DecidableRel G.Adj]
    (k : ℕ) (F : MatchingFamily G k) :
    coveredBy G k F ≤ maxCovered G k := by
  classical
  exact Finset.le_sup (f := fun F => coveredBy G k F) (Finset.mem_univ F)

/-- Any 3 perfect matchings give a matching family covering covered3Card edges. -/
lemma covered3Card_le_maxCovered_three (G : SimpleGraph V) [DecidableRel G.Adj]
    (M1 M2 M3 : Cubic.Matching.PerfectMatchingEdges G) :
    covered3Card G M1 M2 M3 ≤ maxCovered G 3 := by
  classical
  let F : MatchingFamily G 3 := fun i =>
    if i.val = 0 then M1 else if i.val = 1 then M2 else M3
  have h_cov : coveredBy G 3 F ≥ covered3Card G M1 M2 M3 := by
    dsimp [coveredBy, familyUnion, covered3Card]
    apply card_le_card
    intro e he
    simp only [mem_union] at he
    simp only [mem_biUnion, mem_univ, true_and]
    rcases he with (he1 | he2) | he3
    · refine ⟨⟨0, by omega⟩, ?_⟩
      dsimp [F]
      exact he1
    · refine ⟨⟨1, by omega⟩, ?_⟩
      dsimp [F]
      exact he2
    · refine ⟨⟨2, by omega⟩, ?_⟩
      dsimp [F]
      exact he3
  have h_le := coveredBy_le_maxCovered G 3 F
  exact h_cov.trans h_le

/-- The union of the three matchings of a `Fin 3`-indexed family, as a card. -/
lemma coveredBy_three_eq_card_union (G : SimpleGraph V) [DecidableRel G.Adj] (F : MatchingFamily G 3) :
    coveredBy G 3 F = ((F 0).val ∪ (F 1).val ∪ (F 2).val).card := by
  have h : familyUnion G 3 F = (F 0).val ∪ (F 1).val ∪ (F 2).val := by
    ext e
    simp only [familyUnion, mem_biUnion, mem_univ, true_and, mem_union]
    constructor
    · rintro ⟨i, hi⟩
      fin_cases i
      · exact Or.inl (Or.inl hi)
      · exact Or.inl (Or.inr hi)
      · exact Or.inr hi
    · rintro ((h0 | h1) | h2)
      · exact ⟨0, h0⟩
      · exact ⟨1, h1⟩
      · exact ⟨2, h2⟩
  unfold coveredBy
  rw [h]

/-- Any two perfect matchings give a matching family covering matchingUnionCard edges. -/
lemma matchingUnionCard_le_maxCovered_two (G : SimpleGraph V) [DecidableRel G.Adj]
    (M1 M2 : Cubic.Matching.PerfectMatchingEdges G) :
    matchingUnionCard G M1 M2 ≤ maxCovered G 2 := by
  classical
  let F : MatchingFamily G 2 := fun i => if i.val = 0 then M1 else M2
  have h_cov : coveredBy G 2 F ≥ matchingUnionCard G M1 M2 := by
    dsimp [coveredBy, familyUnion, matchingUnionCard]
    apply card_le_card
    intro e he
    simp only [mem_union] at he
    simp only [mem_biUnion, mem_univ, true_and]
    rcases he with he1 | he2
    · refine ⟨⟨0, by omega⟩, ?_⟩
      dsimp [F]
      exact he1
    · refine ⟨⟨1, by omega⟩, ?_⟩
      dsimp [F]
      exact he2
  exact h_cov.trans (coveredBy_le_maxCovered G 2 F)

/-- Upper bound for the maximum 3-cover from a uniform bound over all triples of matchings. -/
lemma maxCovered_three_le_of_all (G : SimpleGraph V) [DecidableRel G.Adj]
    (k : ℕ) (h : ∀ M1 M2 M3 : Cubic.Matching.PerfectMatchingEdges G, (M1.val ∪ M2.val ∪ M3.val).card ≤ k) :
    maxCovered G 3 ≤ k := by
  classical
  apply Finset.sup_le
  intro F _
  rw [coveredBy_three_eq_card_union]
  exact h _ _ _

/-- Lower bound for the maximum 3-cover from a witnessing triple of matchings. -/
lemma maxCovered_three_ge_of_witness (G : SimpleGraph V) [DecidableRel G.Adj]
    (k : ℕ) (M1 M2 M3 : Cubic.Matching.PerfectMatchingEdges G) (h : k ≤ (M1.val ∪ M2.val ∪ M3.val).card) :
    k ≤ maxCovered G 3 :=
  h.trans (covered3Card_le_maxCovered_three G M1 M2 M3)

/-- The maximum 3-cover is the maximum over triples of perfect matchings. -/
lemma maxCovered_three_eq_sup (G : SimpleGraph V) [DecidableRel G.Adj] :
    maxCovered G 3 = Finset.univ.sup (fun t : Cubic.Matching.PerfectMatchingEdges G × Cubic.Matching.PerfectMatchingEdges G × Cubic.Matching.PerfectMatchingEdges G =>
      covered3Card G t.1 t.2.1 t.2.2) := by
  classical
  apply le_antisymm
  · apply maxCovered_three_le_of_all
    intro M1 M2 M3
    exact (Finset.le_sup (f := fun t : Cubic.Matching.PerfectMatchingEdges G × Cubic.Matching.PerfectMatchingEdges G × Cubic.Matching.PerfectMatchingEdges G =>
      covered3Card G t.1 t.2.1 t.2.2) (Finset.mem_univ (M1, M2, M3)))
  · apply Finset.sup_le
    rintro ⟨M1, M2, M3⟩ _
    exact covered3Card_le_maxCovered_three G M1 M2 M3

/-- Priority 3: The general uniform 1/3 extension step:
    Given any subset of edges U covered by previous matchings, uniform rounding supplies
    another perfect matching covering at least 1/3 of the remaining edges, satisfying
    3 * (U ∪ M).card >= |E| + 2 * |U|. -/
theorem uniform_extension_step (G : SimpleGraph V) [DecidableRel G.Adj]
    (hC : IsCubic G) (hOdd : OddBoundaryGeThree G)
    (U : Finset (Sym2 V)) (hU : U ⊆ G.edgeFinset) :
    ∃ M : Cubic.Matching.PerfectMatchingEdges G,
      3 * (U ∪ M.val).card ≥ G.edgeFinset.card + 2 * U.card := by
  classical
  have hw := uniformWeight_is_fractional G hC hOdd
  let c : Sym2 V → ℚ := fun e => if e ∈ G.edgeFinset \ U then 1 else 0
  obtain ⟨M, h_obj, _⟩ := edmonds_weighted_rounding G (uniformWeight G) hw c
  refine ⟨M, ?_⟩
  have h_obj_M : objective c G M = ((M.val \ U).card : ℚ) := by
    dsimp [objective, c]
    have h_eq : (∑ e ∈ M.val, if e ∈ G.edgeFinset \ U then (1 : ℚ) else 0) =
        ∑ e ∈ M.val \ U, (1 : ℚ) := by
      rw [← Finset.sum_filter]
      apply Finset.sum_congr
      · ext e; simp only [mem_filter, mem_sdiff]; constructor
        · rintro ⟨heM, _, heU⟩; exact ⟨heM, heU⟩
        · rintro ⟨heM, heU⟩; exact ⟨heM, M.property.1 heM, heU⟩
      · intros; rfl
    rw [h_eq, Finset.sum_const, nsmul_eq_mul, mul_one]
  have h_avg : (∑ e ∈ G.edgeFinset, c e * uniformWeight G e) =
      ((G.edgeFinset.card - U.card : ℕ) : ℚ) * (1 / 3) := by
    dsimp [c, uniformWeight]
    have h_term : ∀ e ∈ G.edgeFinset,
        (if e ∈ G.edgeFinset \ U then (1 : ℚ) else 0) * (if e ∈ G.edgeFinset then 1 / 3 else 0) =
        (if e ∈ G.edgeFinset \ U then (1 / 3 : ℚ) else 0) := by
      intro e he
      by_cases heU : e ∈ U
      · have h_not : e ∉ G.edgeFinset \ U := fun h => (mem_sdiff.mp h).2 heU
        simp only [ite_eq_right h_not, zero_mul]
      · have h_in : e ∈ G.edgeFinset \ U := mem_sdiff.mpr ⟨he, heU⟩
        simp only [ite_eq_left h_in, ite_eq_left he, one_mul]
    have h_sum_rew : (∑ e ∈ G.edgeFinset,
        (if e ∈ G.edgeFinset \ U then (1 : ℚ) else 0) * (if e ∈ G.edgeFinset then 1 / 3 else 0)) =
        ∑ e ∈ G.edgeFinset, (if e ∈ G.edgeFinset \ U then (1 / 3 : ℚ) else 0) :=
      Finset.sum_congr rfl h_term
    rw [h_sum_rew, ← Finset.sum_filter, Finset.filter_mem_eq_inter,
      inter_eq_right.mpr sdiff_subset, Finset.sum_const, nsmul_eq_mul]
    rw [Finset.card_sdiff, inter_eq_left.mpr hU]
  rw [h_obj_M, h_avg] at h_obj
  have h_cov : (U ∪ M.val).card = U.card + (M.val \ U).card := by
    have h_split : U ∪ M.val = U ∪ (M.val \ U) := by ext e; simp only [mem_union, mem_sdiff]; tauto
    have h_disj : Disjoint U (M.val \ U) := disjoint_sdiff_self_right
    rw [h_split, card_union_of_disjoint h_disj]
  have h_cov_cast : ((U ∪ M.val).card : ℚ) = (U.card : ℚ) + ((M.val \ U).card : ℚ) := by
    push_cast [h_cov]; rfl
  have h_sub_le : U.card ≤ G.edgeFinset.card := card_le_card hU
  have h_sub_cast : (((G.edgeFinset.card - U.card : ℕ) : ℚ)) =
      (G.edgeFinset.card : ℚ) - (U.card : ℚ) := Nat.cast_sub h_sub_le
  rw [h_sub_cast] at h_obj
  have h_three_q : 3 * ((U ∪ M.val).card : ℚ) ≥
      (G.edgeFinset.card : ℚ) + 2 * (U.card : ℚ) := by
    rw [h_cov_cast]
    linarith [h_obj]
  exact_mod_cast h_three_q

/-- Work Package 2A: General extension recurrence for arbitrary k matchings:
    3 * maxCovered G (k + 1) >= |E(G)| + 2 * maxCovered G k. -/
theorem general_extension_recurrence (G : SimpleGraph V) [DecidableRel G.Adj]
    [Nonempty (Cubic.Matching.PerfectMatchingEdges G)] (hC : IsCubic G) (hOdd : OddBoundaryGeThree G) (k : ℕ) :
    3 * maxCovered G (k + 1) ≥ G.edgeFinset.card + 2 * maxCovered G k := by
  classical
  obtain ⟨F_max, hF_max⟩ : ∃ F : MatchingFamily G k, coveredBy G k F = maxCovered G k := by
    have h_nonempty : (Finset.univ : Finset (MatchingFamily G k)).Nonempty := Finset.univ_nonempty
    obtain ⟨F, _, hF⟩ := Finset.exists_mem_eq_sup Finset.univ h_nonempty (fun F => coveredBy G k F)
    exact ⟨F, hF.symm⟩
  let U := familyUnion G k F_max
  have hU_sub : U ⊆ G.edgeFinset := by
    intro e he
    simp only [U, familyUnion, mem_biUnion, mem_univ, true_and] at he
    obtain ⟨i, hi⟩ := he
    exact (F_max i).property.1 hi
  obtain ⟨M_next, h_step⟩ := uniform_extension_step G hC hOdd U hU_sub
  let F_next : MatchingFamily G (k + 1) := Fin.snoc (fun i => F_max i) M_next
  have h_cov_next : coveredBy G (k + 1) F_next ≥ (U ∪ M_next.val).card := by
    dsimp [coveredBy, familyUnion]
    apply card_le_card
    intro e he
    simp only [mem_union] at he
    rcases he with heU | heM
    · simp only [U, familyUnion, mem_biUnion, mem_univ, true_and] at heU
      obtain ⟨i, hi⟩ := heU
      simp only [mem_biUnion, mem_univ, true_and]
      refine ⟨Fin.castSucc i, ?_⟩
      dsimp [F_next]
      rw [Fin.snoc_castSucc]
      exact hi
    · simp only [mem_biUnion, mem_univ, true_and]
      refine ⟨Fin.last k, ?_⟩
      dsimp [F_next]
      rw [Fin.snoc_last]
      exact heM
  have h_bound : 3 * coveredBy G (k + 1) F_next ≥ G.edgeFinset.card + 2 * coveredBy G k F_max := by
    have : coveredBy G k F_max = U.card := rfl
    rw [this]
    linarith [h_step, h_cov_next]
  have h_max_le := coveredBy_le_maxCovered G (k + 1) F_next
  rw [hF_max] at h_bound
  linarith

/-- Unconditional base case: 35 * maxCovered G 3 >= 27 * |E(G)| for odd-boundary cubic graphs. -/
theorem kkn_maxCovered_three (G : SimpleGraph V) [DecidableRel G.Adj]
    (hC : IsCubic G) (hOdd : OddBoundaryGeThree G) :
    haveI : Nonempty (Cubic.Matching.PerfectMatchingEdges G) := by
      obtain ⟨M1, _, _, _⟩ := kkn_twenty_seven_thirty_fifths G hC hOdd; exact ⟨M1⟩
    35 * maxCovered G 3 ≥ 27 * G.edgeFinset.card := by
  have : Nonempty (Cubic.Matching.PerfectMatchingEdges G) := by
    obtain ⟨M1, _, _, _⟩ := kkn_twenty_seven_thirty_fifths G hC hOdd; exact ⟨M1⟩
  obtain ⟨M1, M2, M3, h_cov⟩ := kkn_twenty_seven_thirty_fifths G hC hOdd
  have h_le := covered3Card_le_maxCovered_three G M1 M2 M3
  linarith

/-- Paper-facing unconditional base case for standard bridgeless cubic graphs. -/
theorem kkn_maxCovered_three_bridgeless (G : SimpleGraph V) [DecidableRel G.Adj]
    (hC : IsCubic G) (hB : SimpleGraph.HasNoBridge G) :
    haveI : Nonempty (Cubic.Matching.PerfectMatchingEdges G) := by
      have hOdd := oddBoundaryGeThree_of_hasNoBridge G hC hB
      obtain ⟨M1, _, _, _⟩ := kkn_twenty_seven_thirty_fifths G hC hOdd; exact ⟨M1⟩
    35 * maxCovered G 3 ≥ 27 * G.edgeFinset.card := by
  have hOdd := oddBoundaryGeThree_of_hasNoBridge G hC hB
  exact kkn_maxCovered_three G hC hOdd

/-- Unconditional iterated KKN extension bound for arbitrary k >= 3:
    35 * 3^t * maxCovered G (3 + t) >= (35 * 3^t - 8 * 2^t) * |E(G)|. -/
theorem iterated_kkn_extension (G : SimpleGraph V) [DecidableRel G.Adj]
    (hC : IsCubic G) (hOdd : OddBoundaryGeThree G) (t : ℕ) :
    haveI : Nonempty (Cubic.Matching.PerfectMatchingEdges G) := by
      obtain ⟨M1, _, _, _⟩ := kkn_twenty_seven_thirty_fifths G hC hOdd; exact ⟨M1⟩
    35 * 3^t * maxCovered G (3 + t) ≥ (35 * 3^t - 8 * 2^t) * G.edgeFinset.card := by
  have : Nonempty (Cubic.Matching.PerfectMatchingEdges G) := by
    obtain ⟨M1, _, _, _⟩ := kkn_twenty_seven_thirty_fifths G hC hOdd; exact ⟨M1⟩
  have h_base := kkn_maxCovered_three G hC hOdd
  induction t with
  | zero =>
    simp only [pow_zero, mul_one, Nat.add_zero]
    have : 35 * 1 - 8 * 1 = 27 := by omega
    rw [this]
    exact h_base
  | succ t ih =>
    have h_rec := general_extension_recurrence G hC hOdd (3 + t)
    have := kkn_iterated_arithmetic t (maxCovered G (3 + (t + 1))) (maxCovered G (3 + t)) G.edgeFinset.card h_rec ih
    exact this

/-- Work Package 2A: Explicit unconditional four-matching specialization:
    105 * maxCovered G 4 >= 89 * |E(G)|. -/
theorem four_matching_specialization (G : SimpleGraph V) [DecidableRel G.Adj]
    (hC : IsCubic G) (hOdd : OddBoundaryGeThree G) :
    haveI : Nonempty (Cubic.Matching.PerfectMatchingEdges G) := by
      obtain ⟨M1, _, _, _⟩ := kkn_twenty_seven_thirty_fifths G hC hOdd; exact ⟨M1⟩
    105 * maxCovered G 4 ≥ 89 * G.edgeFinset.card := by
  have h := iterated_kkn_extension G hC hOdd 1
  simp only [pow_one] at h
  exact h

/-- Paper-facing four-matching theorem for standard bridgeless cubic graphs:
    105 * maxCovered G 4 >= 89 * |E(G)|. -/
theorem four_matching_specialization_bridgeless (G : SimpleGraph V) [DecidableRel G.Adj]
    (hC : IsCubic G) (hB : SimpleGraph.HasNoBridge G) :
    haveI : Nonempty (Cubic.Matching.PerfectMatchingEdges G) := by
      have hOdd := oddBoundaryGeThree_of_hasNoBridge G hC hB
      obtain ⟨M1, _, _, _⟩ := kkn_twenty_seven_thirty_fifths G hC hOdd; exact ⟨M1⟩
    105 * maxCovered G 4 ≥ 89 * G.edgeFinset.card := by
  have hOdd := oddBoundaryGeThree_of_hasNoBridge G hC hB
  exact four_matching_specialization G hC hOdd

/-- Delete matching j from a 4-matching family to obtain a 3-matching family. -/
def deleteMatching (G : SimpleGraph V) [DecidableRel G.Adj]
    (F : MatchingFamily G 4) (j : Fin 4) : MatchingFamily G 3 :=
  fun i => F (if i.val < j.val then ⟨i.val, by omega⟩ else ⟨i.val + 1, by omega⟩)

/-- Double sum lemma: the sum of edge depths over all graph edges equals k * |V| / 2. -/
lemma sum_edgeDepth_eq_half_vertices (G : SimpleGraph V) [DecidableRel G.Adj]
    (k : ℕ) (F : MatchingFamily G k) :
    2 * (∑ e ∈ G.edgeFinset, edgeDepth G k F e) = k * Fintype.card V := by
  classical
  dsimp [edgeDepth]
  have h_sum_filter : (∑ e ∈ G.edgeFinset, (Finset.univ.filter (fun i : Fin k => e ∈ (F i).val)).card) =
      ∑ e ∈ G.edgeFinset, ∑ i : Fin k, (if e ∈ (F i).val then 1 else 0) := by
    apply Finset.sum_congr rfl
    intro e _
    exact Finset.card_filter (fun i : Fin k => e ∈ (F i).val) Finset.univ
  rw [h_sum_filter, Finset.sum_comm]
  have h_each : ∀ i : Fin k, (∑ e ∈ G.edgeFinset, (if e ∈ (F i).val then 1 else 0)) = (F i).val.card := by
    intro i
    have h_sub : (F i).val ⊆ G.edgeFinset := (F i).property.1
    have h_eq : (G.edgeFinset.filter (fun e => e ∈ (F i).val)) = (F i).val := by
      ext e; simp only [mem_filter]; constructor
      · rintro ⟨_, he⟩; exact he
      · intro he; exact ⟨h_sub he, he⟩
    have h_card_filt := (Finset.card_filter (fun e => e ∈ (F i).val) G.edgeFinset).symm
    rw [h_card_filt, h_eq]
  have h_sum_rew : (∑ i : Fin k, ∑ e ∈ G.edgeFinset, (if e ∈ (F i).val then 1 else 0)) =
      ∑ i : Fin k, (F i).val.card := Finset.sum_congr rfl (fun i _ => h_each i)
  rw [h_sum_rew, Finset.mul_sum]
  have h_each_card : ∀ i : Fin k, 2 * (F i).val.card = Fintype.card V := fun i => matching_card_eq G (F i)
  have h_sum_cards : (∑ i : Fin k, 2 * (F i).val.card) = k * Fintype.card V := by
    have : (∑ i : Fin k, 2 * (F i).val.card) = ∑ i : Fin k, Fintype.card V :=
      Finset.sum_congr rfl (fun i _ => h_each_card i)
    rw [this, Finset.sum_const, card_univ, Fintype.card_fin]
    rfl
  exact h_sum_cards

/-- For cubic graphs, 3 * sum of edge depths under 4 matchings equals 4 * |E(G)|. -/
lemma three_mul_sum_edgeDepth_four (G : SimpleGraph V) [DecidableRel G.Adj]
    (hC : IsCubic G) (F : MatchingFamily G 4) :
    3 * (∑ e ∈ G.edgeFinset, edgeDepth G 4 F e) = 4 * G.edgeFinset.card := by
  have h_sum := sum_edgeDepth_eq_half_vertices G 4 F
  have h_edge : 2 * G.edgeFinset.card = 3 * Fintype.card V := cubic_edge_count G hC
  omega

/-- In a cubic 4-cover, every graph edge has depth at most 2. -/
lemma edgeDepth_le_two_of_cubic_four_cover (G : SimpleGraph V) [DecidableRel G.Adj]
    (hC : IsCubic G) (F : MatchingFamily G 4) (h_cov : familyUnion G 4 F = G.edgeFinset)
    (e : Sym2 V) (he : e ∈ G.edgeFinset) :
    edgeDepth G 4 F e ≤ 2 := by
  classical
  induction e using Sym2.ind with
  | _ u v =>
    have hu_e : u ∈ s(u, v) := Sym2.mem_mk_left u v
    let I := SimpleGraph.incident G u
    have hI_card : I.card = 3 := hC u
    have heI : s(u, v) ∈ I := by
      dsimp [I, SimpleGraph.incident]
      exact mem_filter.mpr ⟨he, hu_e⟩
    have h_sum_I : (∑ x ∈ I, edgeDepth G 4 F x) = 4 := by
      dsimp [edgeDepth]
      have h_swap : (∑ x ∈ I, (Finset.univ.filter (fun i : Fin 4 => x ∈ (F i).val)).card) =
          ∑ i : Fin 4, (I.filter (fun x => x ∈ (F i).val)).card := by
        have h1 : (∑ x ∈ I, (Finset.univ.filter (fun i : Fin 4 => x ∈ (F i).val)).card) =
            ∑ x ∈ I, ∑ i : Fin 4, (if x ∈ (F i).val then 1 else 0) := by
          apply Finset.sum_congr rfl; intro x _; exact Finset.card_filter _ Finset.univ
        rw [h1, Finset.sum_comm]
        apply Finset.sum_congr rfl; intro i _
        have h2 := (Finset.card_filter (fun x => x ∈ (F i).val) I).symm
        rw [h2]
      rw [h_swap]
      have h_each_i : ∀ i : Fin 4, (I.filter (fun x => x ∈ (F i).val)).card = 1 := by
        intro i
        have hM := (F i).property.2 u
        have h_sub : (F i).val ⊆ G.edgeFinset := (F i).property.1
        have h_eq : (I.filter (fun x => x ∈ (F i).val)) = ((F i).val.filter (fun x => u ∈ x)) := by
          ext x; simp only [mem_filter, I, SimpleGraph.incident]; constructor
          · rintro ⟨⟨hxG, hxu⟩, hxF⟩; exact ⟨hxF, hxu⟩
          · rintro ⟨hxF, hxu⟩; exact ⟨⟨h_sub hxF, hxu⟩, hxF⟩
        rw [h_eq, hM]
      have h_sum_ones : (∑ i : Fin 4, (I.filter (fun x => x ∈ (F i).val)).card) = ∑ i : Fin 4, 1 :=
        Finset.sum_congr rfl (fun i _ => h_each_i i)
      rw [h_sum_ones, Finset.sum_const, card_univ, Fintype.card_fin]
      rfl
    have h_split : (∑ x ∈ I, edgeDepth G 4 F x) =
        edgeDepth G 4 F s(u, v) + ∑ x ∈ I \ {s(u, v)}, edgeDepth G 4 F x := by
      have h_sub : {s(u, v)} ⊆ I := singleton_subset_iff.mpr heI
      rw [← Finset.sum_sdiff h_sub, Finset.sum_singleton, add_comm]
    rw [h_split] at h_sum_I
    have h_rem_card : (I \ {s(u, v)}).card = 2 := by
      have h_sub : {s(u, v)} ⊆ I := singleton_subset_iff.mpr heI
      rw [Finset.card_sdiff, Finset.inter_eq_left.mpr h_sub, hI_card, card_singleton]
    have h_rem_ge : (∑ x ∈ I \ {s(u, v)}, edgeDepth G 4 F x) ≥ 2 := by
      have h_each_ge : ∀ x ∈ I \ {s(u, v)}, edgeDepth G 4 F x ≥ 1 := by
        intro x hx
        have hxI : x ∈ I := (mem_sdiff.mp hx).1
        have hxG : x ∈ G.edgeFinset := (mem_filter.mp hxI).1
        have hxU : x ∈ familyUnion G 4 F := by rw [h_cov]; exact hxG
        dsimp [familyUnion] at hxU
        simp only [mem_biUnion, mem_univ, true_and] at hxU
        obtain ⟨i, hi⟩ := hxU
        dsimp [edgeDepth]
        have : (Finset.univ.filter (fun j : Fin 4 => x ∈ (F j).val)).Nonempty := ⟨i, mem_filter.mpr ⟨mem_univ i, hi⟩⟩
        exact Finset.card_pos.mpr this
      have h_sum_ge := Finset.sum_le_sum (f := fun _ => 1) (g := fun x => edgeDepth G 4 F x) h_each_ge
      rw [Finset.sum_const, h_rem_card, nsmul_eq_mul, mul_one] at h_sum_ge
      exact h_sum_ge
    omega

/-- Characterization of membership in the deleted 3-matching family union. -/
lemma mem_familyUnion_deleteMatching (G : SimpleGraph V) [DecidableRel G.Adj]
    (F : MatchingFamily G 4) (j : Fin 4) (e : Sym2 V) :
    e ∈ familyUnion G 3 (deleteMatching G F j) ↔ ∃ i : Fin 4, i ≠ j ∧ e ∈ (F i).val := by
  dsimp [familyUnion, deleteMatching]
  simp only [mem_biUnion, mem_univ, true_and]
  constructor
  · rintro ⟨i, hi⟩
    by_cases hij : i.val < j.val
    · simp only [ite_eq_left hij] at hi
      refine ⟨⟨i.val, by omega⟩, ?_, hi⟩
      intro h_eq
      have : (⟨i.val, by omega⟩ : Fin 4).val = j.val := congr_arg Fin.val h_eq
      dsimp at this
      omega
    · simp only [ite_eq_right hij] at hi
      refine ⟨⟨i.val + 1, by omega⟩, ?_, hi⟩
      intro h_eq
      have : (⟨i.val + 1, by omega⟩ : Fin 4).val = j.val := congr_arg Fin.val h_eq
      dsimp at this
      omega
  · rintro ⟨i, hij, hi⟩
    by_cases hij_lt : i.val < j.val
    · refine ⟨⟨i.val, by omega⟩, ?_⟩
      simp only [ite_eq_left hij_lt]
      exact hi
    · have hij_gt : i.val > j.val := by
        have : i.val ≠ j.val := fun h => hij (Fin.ext h)
        omega
      have hi_sub : i.val - 1 < 3 := by omega
      refine ⟨⟨i.val - 1, hi_sub⟩, ?_⟩
      have h_not : ¬(i.val - 1 < j.val) := by omega
      simp only [ite_eq_right h_not]
      have h_sub_add : (⟨i.val - 1 + 1, by omega⟩ : Fin 4) = i := by
        ext; dsimp; omega
      rw [h_sub_add]
      exact hi

/-- For any covered edge in a cubic 4-cover, the number of deleted triples covering e is 2 + depth(e). -/
lemma deleteMatching_triple_count (G : SimpleGraph V) [DecidableRel G.Adj]
    (hC : IsCubic G) (F : MatchingFamily G 4) (h_cov : familyUnion G 4 F = G.edgeFinset)
    (e : Sym2 V) (he : e ∈ G.edgeFinset) :
    (Finset.univ.filter (fun j : Fin 4 => e ∈ familyUnion G 3 (deleteMatching G F j))).card =
      2 + edgeDepth G 4 F e := by
  classical
  let S := Finset.univ.filter (fun i : Fin 4 => e ∈ (F i).val)
  have hS_card : S.card = edgeDepth G 4 F e := rfl
  have hS_nonempty : S.Nonempty := by
    have heU : e ∈ familyUnion G 4 F := by rw [h_cov]; exact he
    dsimp [familyUnion] at heU
    simp only [mem_biUnion, mem_univ, true_and] at heU
    obtain ⟨i, hi⟩ := heU
    exact ⟨i, mem_filter.mpr ⟨mem_univ i, hi⟩⟩
  have h_equiv : ∀ j : Fin 4, (e ∈ familyUnion G 3 (deleteMatching G F j)) ↔ (∃ i ∈ S, i ≠ j) := by
    intro j
    rw [mem_familyUnion_deleteMatching]
    constructor
    · rintro ⟨i, hij, hi⟩; exact ⟨i, mem_filter.mpr ⟨mem_univ i, hi⟩, hij⟩
    · rintro ⟨i, hi, hij⟩; exact ⟨i, hij, (mem_filter.mp hi).2⟩
  have h_filter_eq : (Finset.univ.filter (fun j : Fin 4 => e ∈ familyUnion G 3 (deleteMatching G F j))) =
      Finset.univ.filter (fun j : Fin 4 => ∃ i ∈ S, i ≠ j) := by
    ext j; simp only [mem_filter, mem_univ, true_and, h_equiv]
  rw [h_filter_eq]
  have h_compl : (Finset.univ.filter (fun j : Fin 4 => ∃ i ∈ S, i ≠ j)) =
      Finset.univ \ (Finset.univ.filter (fun j : Fin 4 => ∀ i ∈ S, i = j)) := by
    ext j
    simp only [mem_filter, mem_sdiff, mem_univ, true_and]
    push Not
    rfl
  rw [h_compl]
  by_cases hS2 : S.card ≥ 2
  · have h_omit_empty : (Finset.univ.filter (fun j : Fin 4 => ∀ i ∈ S, i = j)) = ∅ := by
      rw [Finset.filter_eq_empty_iff]
      intro j _ hj
      obtain ⟨i1, hi1, i2, hi2, hne⟩ := Finset.one_lt_card.mp hS2
      have h1 := hj i1 hi1
      have h2 := hj i2 hi2
      rw [h1, h2] at hne
      exact hne rfl
    rw [h_omit_empty, sdiff_empty, card_univ, Fintype.card_fin]
    have h_le2 := edgeDepth_le_two_of_cubic_four_cover G hC F h_cov e he
    have : S.card = 2 := by
      have : S.card ≤ 2 := by rw [hS_card]; exact h_le2
      omega
    rw [← hS_card, this]
  · have hS1 : S.card = 1 := by
      have : S.card > 0 := Finset.card_pos.mpr hS_nonempty
      omega
    obtain ⟨j0, hj0⟩ := card_eq_one.mp hS1
    have h_omit_eq : (Finset.univ.filter (fun j : Fin 4 => ∀ i ∈ S, i = j)) = {j0} := by
      ext j; simp only [mem_filter, mem_univ, true_and, mem_singleton]
      constructor
      · intro hj
        have : j0 ∈ S := by rw [hj0]; exact mem_singleton_self j0
        have := hj j0 this
        exact this.symm
      · rintro rfl i hi; rw [hj0, mem_singleton] at hi; exact hi
    rw [h_omit_eq]
    have h_sub_sing : ({j0} : Finset (Fin 4)) ⊆ Finset.univ := subset_univ _
    rw [Finset.card_sdiff, Finset.inter_eq_left.mpr h_sub_sing, card_univ, Fintype.card_fin, card_singleton]
    rw [← hS_card, hS1]

/-- Work Package 2A: Sum of covered edge counts across the four deleted triples. -/
theorem four_cover_triple_coverage_sum (G : SimpleGraph V) [DecidableRel G.Adj]
    (hC : IsCubic G) (F : MatchingFamily G 4) (h_cov : familyUnion G 4 F = G.edgeFinset) :
    3 * (∑ j : Fin 4, coveredBy G 3 (deleteMatching G F j)) = 10 * G.edgeFinset.card := by
  classical
  dsimp [coveredBy]
  have h_interchange : (∑ j : Fin 4, (familyUnion G 3 (deleteMatching G F j)).card) =
      ∑ e ∈ G.edgeFinset, (Finset.univ.filter (fun j : Fin 4 => e ∈ familyUnion G 3 (deleteMatching G F j))).card := by
    have h_card_eq : ∀ j : Fin 4, (familyUnion G 3 (deleteMatching G F j)).card =
        ∑ e ∈ G.edgeFinset, (if e ∈ familyUnion G 3 (deleteMatching G F j) then 1 else 0) := by
      intro j
      have h_sub : familyUnion G 3 (deleteMatching G F j) ⊆ G.edgeFinset := by
        dsimp [familyUnion, deleteMatching]
        intro e he
        simp only [mem_biUnion, mem_univ, true_and] at he
        obtain ⟨i, hi⟩ := he
        exact (deleteMatching G F j i).property.1 hi
      have h_filt_eq : (G.edgeFinset.filter (fun e => e ∈ familyUnion G 3 (deleteMatching G F j))) =
          familyUnion G 3 (deleteMatching G F j) := by
        ext e; simp only [mem_filter]; constructor
        · rintro ⟨_, he⟩; exact he
        · intro he; exact ⟨h_sub he, he⟩
      have h_card_filt := (Finset.card_filter (fun e => e ∈ familyUnion G 3 (deleteMatching G F j)) G.edgeFinset).symm
      rw [h_card_filt, h_filt_eq]
    have h_sum_rew : (∑ j : Fin 4, (familyUnion G 3 (deleteMatching G F j)).card) =
        ∑ j : Fin 4, ∑ e ∈ G.edgeFinset, (if e ∈ familyUnion G 3 (deleteMatching G F j) then 1 else 0) :=
      Finset.sum_congr rfl (fun j _ => h_card_eq j)
    rw [h_sum_rew, Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro e _
    exact (Finset.card_filter (fun j : Fin 4 => e ∈ familyUnion G 3 (deleteMatching G F j)) Finset.univ).symm
  rw [h_interchange]
  have h_each_e : ∀ e ∈ G.edgeFinset,
      (Finset.univ.filter (fun j : Fin 4 => e ∈ familyUnion G 3 (deleteMatching G F j))).card =
        2 + edgeDepth G 4 F e :=
    fun e he => deleteMatching_triple_count G hC F h_cov e he
  have h_sum_e : (∑ e ∈ G.edgeFinset, (Finset.univ.filter (fun j : Fin 4 => e ∈ familyUnion G 3 (deleteMatching G F j))).card) =
      ∑ e ∈ G.edgeFinset, (2 + edgeDepth G 4 F e) := Finset.sum_congr rfl h_each_e
  rw [h_sum_e, Finset.sum_add_distrib]
  have h_sum_2 : (∑ e ∈ G.edgeFinset, 2) = 2 * G.edgeFinset.card := by
    simp [mul_comm]
  rw [h_sum_2]
  have h_depth := three_mul_sum_edgeDepth_four G hC F
  linarith

/-- Work Package 2A: Exact four-cover triple averaging theorem.
    Deleting one matching from a 4-cover always yields a triple covering at least 5/6 of all edges. -/
theorem four_cover_triple_coverage_exact (G : SimpleGraph V) [DecidableRel G.Adj]
    (hC : IsCubic G) (F : MatchingFamily G 4) (h_cov : familyUnion G 4 F = G.edgeFinset) :
    ∃ j : Fin 4, 6 * coveredBy G 3 (deleteMatching G F j) ≥ 5 * G.edgeFinset.card := by
  classical
  have h_sum := four_cover_triple_coverage_sum G hC F h_cov
  obtain ⟨j_max, _, hj_max⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
    (fun j : Fin 4 => coveredBy G 3 (deleteMatching G F j))
  have h_avg : 4 * coveredBy G 3 (deleteMatching G F j_max) ≥ ∑ j : Fin 4, coveredBy G 3 (deleteMatching G F j) := by
    have h_le : (∑ j : Fin 4, coveredBy G 3 (deleteMatching G F j)) ≤
        ∑ j : Fin 4, coveredBy G 3 (deleteMatching G F j_max) := by
      apply Finset.sum_le_sum
      intro j hj
      have h_le_sup := Finset.le_sup (f := fun j => coveredBy G 3 (deleteMatching G F j)) hj
      rw [hj_max] at h_le_sup
      exact h_le_sup
    rw [Finset.sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at h_le
    exact h_le
  refine ⟨j_max, ?_⟩
  exact four_cover_triple_coverage_arithmetic
    (∑ j : Fin 4, coveredBy G 3 (deleteMatching G F j))
    G.edgeFinset.card
    (coveredBy G 3 (deleteMatching G F j_max))
    h_sum h_avg

/-- Work Package 2A: Esperet--Mazzuoccolo four-cover consequence:
    If a cubic graph admits a 4-cover, then 6 * maxCovered G 3 >= 5 * |E(G)|. -/
theorem esperet_mazzuoccolo_four_cover (G : SimpleGraph V) [DecidableRel G.Adj]
    (hC : IsCubic G) (F : MatchingFamily G 4)
    (h_cov : familyUnion G 4 F = G.edgeFinset) :
    6 * maxCovered G 3 ≥ 5 * G.edgeFinset.card := by
  obtain ⟨j, hj⟩ := four_cover_triple_coverage_exact G hC F h_cov
  have h_le := coveredBy_le_maxCovered G 3 (deleteMatching G F j)
  linarith

end SnarkBounds
