module

public import Mathlib.Data.Rat.Lemmas
public import Mathlib.Algebra.Order.Field.Rat
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Positivity
public import SnarkBounds.Hierarchy

@[expose] public section

open Finset SimpleGraph

namespace SnarkBounds

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The third weight vector `z_3` of `thm:cc6lower` (`defect_ratio.tex`), given the first
matching `N1` and the second matching `N2`. -/
def oddCutThirdWeight (G : SimpleGraph V) [DecidableRel G.Adj] (r : ℕ)
    (N1 N2 : Cubic.Matching.PerfectMatchingEdges G) (e : Sym2 V) : ℚ :=
  if e ∈ G.edgeFinset then
    ((2 * (r : ℚ) + 1) * hierarchyZ2 G r N1 e + 1 -
      (if e ∈ N2.val then 1 else 0)) / (2 * (r : ℚ) + 3)
  else 0

/-- On graph edges outside both matchings, the third weight is constant. -/
lemma oddCutThirdWeight_off_matchings (G : SimpleGraph V) [DecidableRel G.Adj]
    (r : ℕ) (N1 N2 : Cubic.Matching.PerfectMatchingEdges G) (e : Sym2 V)
    (he : e ∈ G.edgeFinset) (h1 : e ∉ N1.val) (h2 : e ∉ N2.val) :
    oddCutThirdWeight G r N1 N2 e = ((r : ℚ) + 1) / (2 * (r : ℚ) + 3) := by
  have hz : hierarchyZ2 G r N1 e = (r : ℚ) / (2 * (r : ℚ) + 1) := by
    simp [hierarchyZ2, h1, he]
  simp [oddCutThirdWeight, he, h2, hz]
  have hp1 : 2 * (r : ℚ) + 1 ≠ 0 := by positivity
  have hp3 : 2 * (r : ℚ) + 3 ≠ 0 := by positivity
  field_simp

omit [Fintype V] in
private lemma sum_indicator_eq_card_inter (S T : Finset (Sym2 V)) :
    (∑ e ∈ S, (if e ∈ T then (1 : ℚ) else 0)) = ((S ∩ T).card : ℚ) := by
  rw [← Finset.sum_filter]
  simp only [Finset.sum_const, nsmul_eq_mul, mul_one]
  have hfilter : S.filter (fun e => e ∈ T) = S ∩ T := by
    ext e
    simp [Finset.mem_filter, Finset.mem_inter]
  rw [hfilter]

/-- Boundary evaluation for the third weight vector. -/
lemma oddCutThirdWeight_boundary_eval (G : SimpleGraph V) [DecidableRel G.Adj]
    (r : ℕ) (N1 N2 : Cubic.Matching.PerfectMatchingEdges G) (X : Finset V) :
    (∑ e ∈ SimpleGraph.edgeBoundary G X, oddCutThirdWeight G r N1 N2 e) =
      ((2 * (r : ℚ) + 1) *
          (∑ e ∈ SimpleGraph.edgeBoundary G X, hierarchyZ2 G r N1 e) +
        ((SimpleGraph.edgeBoundary G X).card : ℚ) -
        (crossingCard G N2.val X : ℚ)) / (2 * (r : ℚ) + 3) := by
  classical
  let S := SimpleGraph.edgeBoundary G X
  let p : ℚ := 2 * (r : ℚ) + 1
  have hp : p + 2 ≠ 0 := by dsimp [p]; positivity
  have h_point : ∀ e ∈ S, oddCutThirdWeight G r N1 N2 e =
      (p * hierarchyZ2 G r N1 e + 1 - (if e ∈ N2.val then 1 else 0)) / (p + 2) := by
    intro e he
    have heG : e ∈ G.edgeFinset := (mem_filter.mp he).1
    simp [oddCutThirdWeight, p, heG]
    rw [show 2 * (r : ℚ) + 3 = 2 * (r : ℚ) + 1 + 2 by ring]
  calc
    (∑ e ∈ S, oddCutThirdWeight G r N1 N2 e) =
        ∑ e ∈ S, (p * hierarchyZ2 G r N1 e + 1 -
          (if e ∈ N2.val then 1 else 0)) / (p + 2) := by
          apply Finset.sum_congr rfl
          intro e he
          exact h_point e he
    _ = ((∑ e ∈ S, (p * hierarchyZ2 G r N1 e + 1 -
          (if e ∈ N2.val then 1 else 0))) / (p + 2)) := by
          simp_rw [div_eq_mul_inv]
          rw [Finset.sum_mul]
    _ = ((p * (∑ e ∈ S, hierarchyZ2 G r N1 e) + (S.card : ℚ) -
          (crossingCard G N2.val X : ℚ)) / (p + 2)) := by
          have h_indicator :
              (∑ e ∈ S, (if e ∈ N2.val then (1 : ℚ) else 0)) =
                (crossingCard G N2.val X : ℚ) := by
            rw [sum_indicator_eq_card_inter]
            change ((S ∩ N2.val).card : ℚ) =
              ((N2.val ∩ SimpleGraph.edgeBoundary G X).card : ℚ)
            rw [inter_comm]
          have h_sum :
              (∑ e ∈ S, (p * hierarchyZ2 G r N1 e + 1 -
                (if e ∈ N2.val then 1 else 0))) =
                p * (∑ e ∈ S, hierarchyZ2 G r N1 e) +
                  (S.card : ℚ) - (crossingCard G N2.val X : ℚ) := by
            rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
              h_indicator]
            simp only [Finset.sum_const, nsmul_eq_mul, mul_one]
          rw [h_sum]
    _ = _ := by dsimp [S, p]; ring

/-- The third hierarchical vector is a fractional perfect matching when the
second chosen matching meets every tight odd cut once. -/
lemma oddCutThirdWeight_is_fractional (G : SimpleGraph V) [DecidableRel G.Adj]
    (r : ℕ) (hr : 2 ≤ r) (hC : IsCubic G) (hOdd : OddBoundaryGeThree G)
    (N1 N2 : Cubic.Matching.PerfectMatchingEdges G)
    (hZ : Cubic.Matching.IsFractionalPerfectMatching G (hierarchyZ2 G r N1))
    (hN2_tight : ∀ X : Finset V, Odd X.card →
      (∑ e ∈ SimpleGraph.edgeBoundary G X, hierarchyZ2 G r N1 e) = 1 →
        crossingCard G N2.val X = 1) :
    Cubic.Matching.IsFractionalPerfectMatching G
      (oddCutThirdWeight G r N1 N2) := by
  classical
  let p : ℚ := 2 * (r : ℚ) + 1
  let z := hierarchyZ2 G r N1
  have hrq : (2 : ℚ) ≤ (r : ℚ) := by exact_mod_cast hr
  have hp_pos : 0 < p := by dsimp [p]; linarith
  have hp_nonneg : 0 ≤ p := le_of_lt hp_pos
  have hden_pos : 0 < p + 2 := by linarith
  have hpEq : 2 * (r : ℚ) + 3 = p + 2 := by dsimp [p]; ring
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro e he
    have hz := hZ.1 e he
    simp only [oddCutThirdWeight, ite_eq_left he, hpEq]
    by_cases he2 : e ∈ N2.val
    · simp only [ite_eq_left he2, add_sub_cancel_right]
      change 0 ≤ (p * z e) / (p + 2) ∧ (p * z e) / (p + 2) ≤ 1
      constructor
      · apply div_nonneg
        · exact mul_nonneg hp_nonneg hz.1
        · exact le_of_lt hden_pos
      · rw [div_le_iff₀ hden_pos]
        have hpz_le : p * z e ≤ p := by
          calc p * z e ≤ p * 1 := mul_le_mul_of_nonneg_left hz.2 hp_nonneg
            _ = p := by ring
        linarith
    · simp only [ite_eq_right he2, sub_zero]
      change 0 ≤ (p * z e + 1) / (p + 2) ∧ (p * z e + 1) / (p + 2) ≤ 1
      constructor
      · apply div_nonneg
        · linarith [mul_nonneg hp_nonneg hz.1]
        · exact le_of_lt hden_pos
      · rw [div_le_iff₀ hden_pos]
        have hpz_le : p * z e ≤ p := by
          calc p * z e ≤ p * 1 := mul_le_mul_of_nonneg_left hz.2 hp_nonneg
            _ = p := by ring
        linarith
  · intro e he
    simp [oddCutThirdWeight, he]
  · intro v
    let I := SimpleGraph.incident G v
    have hI_card : (I.card : ℚ) = 3 := by
      dsimp [I, SimpleGraph.incident]
      exact_mod_cast hC v
    have hN2_sum :
        (∑ e ∈ I, (if e ∈ N2.val then (1 : ℚ) else 0)) = 1 := by
      rw [Finset.sum_boole]
      have hIeq : I.filter (fun e => e ∈ N2.val) = N2.val.filter (fun e => v ∈ e) := by
        ext e
        simp only [I, SimpleGraph.incident, Finset.mem_filter]
        constructor
        · rintro ⟨⟨_, hv⟩, heN⟩
          exact ⟨heN, hv⟩
        · rintro ⟨heN, hv⟩
          exact ⟨⟨N2.property.1 heN, hv⟩, heN⟩
      rw [hIeq, N2.property.2 v]
      norm_num
    have hZ_sum : (∑ e ∈ I, z e) = 1 := hZ.2.2.1 v
    have hnum_sum :
        (∑ e ∈ I, (p * z e + 1 - (if e ∈ N2.val then (1 : ℚ) else 0))) = p + 2 := by
      rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
        hZ_sum, hN2_sum]
      simp only [Finset.sum_const, nsmul_eq_mul, mul_one, hI_card]
      ring
    have hpoint : ∀ e ∈ I, oddCutThirdWeight G r N1 N2 e =
        (p * z e + 1 - (if e ∈ N2.val then 1 else 0)) / (p + 2) := by
      intro e he
      have heG : e ∈ G.edgeFinset := (mem_filter.mp he).1
      simp [oddCutThirdWeight, p, z, heG]
      rw [show 2 * (r : ℚ) + 3 = 2 * (r : ℚ) + 1 + 2 by ring]
    calc
      (∑ e ∈ SimpleGraph.incident G v, oddCutThirdWeight G r N1 N2 e) =
          ∑ e ∈ I, (p * z e + 1 - (if e ∈ N2.val then 1 else 0)) / (p + 2) := by
            apply Finset.sum_congr rfl
            intro e he
            exact hpoint e he
      _ = ((∑ e ∈ I, (p * z e + 1 - (if e ∈ N2.val then 1 else 0))) / (p + 2)) := by
            simp_rw [div_eq_mul_inv]
            rw [Finset.sum_mul]
      _ = 1 := by rw [hnum_sum]; exact (div_self (ne_of_gt hden_pos))
  · intro X hX
    rw [oddCutThirdWeight_boundary_eval, hpEq, le_div_iff₀ hden_pos, one_mul]
    change p + 2 ≤ p *
      (∑ e ∈ SimpleGraph.edgeBoundary G X, z e) +
        ((SimpleGraph.edgeBoundary G X).card : ℚ) - (crossingCard G N2.val X : ℚ)
    let k := (SimpleGraph.edgeBoundary G X).card
    let a := crossingCard G N1.val X
    have hk_odd : Odd k := by
      dsimp [k]
      exact odd_boundary_of_odd G hC X hX
    have ha_odd : Odd a := by
      dsimp [a]
      exact odd_crossingCard_of_odd G N1 X hX
    have ha_le : a ≤ k := by
      dsimp [a, k, crossingCard]
      exact card_le_card inter_subset_right
    have hz_cut : 1 ≤ ∑ e ∈ SimpleGraph.edgeBoundary G X, z e := by
      exact hZ.2.2.2 X hX
    by_cases hz_eq : (∑ e ∈ SimpleGraph.edgeBoundary G X, z e) = 1
    · have hN2 := hN2_tight X hX (by simpa [z] using hz_eq)
      have hk_ge := hOdd X hX
      have hkq : 3 ≤ ((SimpleGraph.edgeBoundary G X).card : ℚ) := by exact_mod_cast hk_ge
      have hN2q : (crossingCard G N2.val X : ℚ) = 1 := by exact_mod_cast hN2
      have hz_eq' : (∑ e ∈ SimpleGraph.edgeBoundary G X, hierarchyZ2 G r N1 e) = 1 := by
        simpa [z] using hz_eq
      rw [hz_eq', hN2q]
      linarith
    · have hz_gt : 1 < ∑ e ∈ SimpleGraph.edgeBoundary G X, z e := by
        rcases lt_or_eq_of_le hz_cut with hlt | heq
        · exact hlt
        · exact False.elim (hz_eq heq.symm)
      have hDiff_even : ∃ t, k - a = 2 * t := by
        rcases hk_odd with ⟨u, hu⟩
        rcases ha_odd with ⟨v, hv⟩
        refine ⟨u - v, ?_⟩
        omega
      rcases ha_odd with ⟨u, hu⟩
      rcases hDiff_even with ⟨t, ht⟩
      let n := a + r * (k - a)
      have hn_odd : Odd n := by
        refine ⟨u + r * t, ?_⟩
        dsimp [n]
        have ht' : k - (2 * u + 1) = 2 * t := by rw [← hu]; exact ht
        rw [hu, ht']
        ring
      have hEval := hierarchyZ2_boundary_eval G r N1 X
      have hCastDiff : (k : ℚ) - (a : ℚ) = ((k - a : ℕ) : ℚ) := by
        simpa [k, a] using (Nat.cast_sub ha_le).symm
      have hPz : p * (∑ e ∈ SimpleGraph.edgeBoundary G X, z e) = (n : ℚ) := by
        rw [show z = hierarchyZ2 G r N1 by rfl, hEval]
        rw [hCastDiff]
        dsimp [n, a, k, p]
        norm_cast
        field_simp
      have hp_lt_n : 2 * r + 1 < n := by
        have : (2 * (r : ℚ) + 1) < (n : ℚ) := by
          rw [← hPz]
          nlinarith [mul_pos hp_pos (sub_pos.mpr hz_gt)]
        exact_mod_cast this
      have hn_ge : 2 * r + 3 ≤ n := by
        rcases hn_odd with ⟨t, ht⟩
        omega
      have hPz_ge : p + 2 ≤ p * (∑ e ∈ SimpleGraph.edgeBoundary G X, z e) := by
        rw [show p + 2 = (2 * (r : ℚ) + 3) by dsimp [p]; ring, hPz]
        exact_mod_cast hn_ge
      have hN2_le : crossingCard G N2.val X ≤ k := by
        dsimp [k, crossingCard]
        exact card_le_card inter_subset_right
      have hN2_rem : 0 ≤ (k : ℚ) - (crossingCard G N2.val X : ℚ) := by
        exact_mod_cast Nat.zero_le (k - crossingCard G N2.val X)
      dsimp [p, z]
      linarith [hPz_ge, hN2_rem]

end SnarkBounds
