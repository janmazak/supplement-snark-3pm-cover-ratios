module

public import SnarkBounds.DefectRatio.Interpolation
public import SnarkBounds.DefectRatio.CC5Defect
public import SnarkBounds.DefectRatio.CC5Cyclic

@[expose] public section

/-!
# Realizing all rational ratios in `[25/27, 1)` (`thm:cc5interval`)

Combines:
- `cc5_coverage_ratio_rep12`: `m_3(D(cc5Rep12 w)) = (25 a + 5 b) / (27 a + 5 b)`
  for `a = cc5CountP w >= 1`, `b = cc5CountC w >= 0`,
- `cc5_cyclicallyExactly_five` and `cc5_girth_five`: every such `D(cc5Rep12 w)`
  (when the underlying half-length `k` makes `12 * k >= 3`) is a cubic graph
  with cyclic edge-connectivity `5` and girth `5`,
- `interpolation_lemma` (`alpha = 27, beta = 5, delta = 2`):

to conclude that every rational `p / q` with `25 / 27 <= p / q < 1` is the
3-cover coverage ratio `m_3(G)` of infinitely many cubic graphs of girth `5`
and cyclic edge-connectivity `5` (`cc5_interval_realizes`).
-/

namespace SnarkBounds.DefectRatio

open Finset SimpleGraph

/-- Class predicate for cubic graphs of girth `5` and cyclic edge-connectivity `5`. -/
def IsGirth5CC5 : CubicGraphClass := fun G =>
  G.girth = 5 ∧ G.CyclicallyExactly 5

/-- Every rational `p / q` in `[25 / 27, 1)` (written `25 * q <= 27 * p` and `p < q`
with `0 < q`) is realized as `m_3(G)` by infinitely many cubic graphs of girth `5`
and cyclic edge-connectivity `5` (`thm:cc5interval`). -/
theorem cc5_interval_realizes :
    ∀ p q : Nat, 0 < q → p < q → 27 * q ≤ 27 * p + 2 * q →
      RealizesRatioInfinitelyOften IsGirth5CC5 p q := by
  refine interpolation_lemma IsGirth5CC5 27 5 2 (by decide) (by decide) (by decide) ?_
  intro a b ha N
  let t : Nat := N + 1
  let k : Nat := t * (a + b)
  have hk_pos : 0 < k := Nat.mul_pos (Nat.succ_pos N) (by omega)
  have : NeZero k := ⟨by omega⟩
  have h12k : 3 ≤ 12 * k := by omega
  let w : Fin (2 * k) → CC5Letter := fun i =>
    if i.val < 2 * t * a then .P else .C
  have hwa : cc5CountP w = 2 * t * a := by
    unfold cc5CountP
    have hfilt : (univ.filter fun i : Fin (2 * k) => w i = .P) =
        univ.filter fun i : Fin (2 * k) => i.val < 2 * t * a := by
      ext i
      simp only [mem_filter, mem_univ, true_and, w]
      by_cases h : i.val < 2 * t * a <;> simp [h]
    rw [hfilt]
    have hle : 2 * t * a ≤ 2 * k := by dsimp [k]; nlinarith
    have hsub : (univ.filter fun i : Fin (2 * k) => i.val < 2 * t * a) =
        (univ : Finset (Fin (2 * t * a))).map
          ⟨fun m => ⟨m.val, lt_of_lt_of_le m.isLt hle⟩,
           fun m1 m2 h => Fin.ext (by simpa using congrArg Fin.val h)⟩ := by
      ext i
      simp only [mem_filter, mem_univ, true_and, mem_map]
      constructor
      · intro hi; exact ⟨⟨i.val, hi⟩, Fin.ext rfl⟩
      · rintro ⟨m, rfl⟩; exact m.isLt
    rw [hsub, card_map, card_fin]
  have hwb : cc5CountC w = 2 * t * b := by
    have htot := cc5CountP_add_countC w
    rw [hwa] at htot
    have hk_eq : 2 * k = 2 * t * a + 2 * t * b := by dsimp [k]; ring
    omega
  let W := cc5Rep12 w
  let G := cc5WordGraph W
  refine ⟨CC5WordVertex W, inferInstance, inferInstance, G, inferInstance, ?_, ?_, ?_, ?_⟩
  · rw [cc5WordVertex_card, cc5CountP_rep12 w, cc5CountC_rep12 w, hwa, hwb]
    have h1 : t ≤ t * a := Nat.le_mul_of_pos_right t ha
    have htN : N < t := Nat.lt_succ_self N
    nlinarith [Nat.zero_le (t * b)]
  · exact cc5WordGraph_cubic W
  · exact ⟨cc5_girth_five h12k W, cc5_cyclicallyExactly_five h12k W⟩
  · obtain ⟨M0, hcov⟩ := cc5_coverage_ratio_rep12 w
    rw [hwa, hwb] at hcov
    refine ⟨M0, ?_⟩
    have hm_pos : 0 < 2 * t := Nat.mul_pos (by decide) (Nat.succ_pos N)
    have h2le : 2 * a ≤ 27 * a + 5 * b := by omega
    have hle2 : 2 * (2 * t * a) ≤ 2 * t * (27 * a + 5 * b) := by
      calc 2 * (2 * t * a) = 2 * t * (2 * a) := by ring
        _ ≤ 2 * t * (27 * a + 5 * b) := Nat.mul_le_mul_left _ h2le
    have hsub2 : 2 * t * (27 * a + 5 * b) - 2 * (2 * t * a) =
        2 * t * (27 * a + 5 * b - 2 * a) := by
      zify [h2le, hle2]
      ring
    rw [show 27 * (2 * t * a) + 5 * (2 * t * b) = 2 * t * (27 * a + 5 * b) by ring, hsub2] at hcov
    have hmul : (2 * t) * ((27 * a + 5 * b) * maxCovered G 3) =
        (2 * t) * ((27 * a + 5 * b - 2 * a) * G.edgeFinset.card) := by
      calc
        (2 * t) * ((27 * a + 5 * b) * maxCovered G 3)
            = (2 * t) * (27 * a + 5 * b) * maxCovered G 3 := by ring
        _ = (2 * t) * (27 * a + 5 * b - 2 * a) * G.edgeFinset.card := hcov
        _ = (2 * t) * ((27 * a + 5 * b - 2 * a) * G.edgeFinset.card) := by ring
    exact Nat.eq_of_mul_eq_mul_left hm_pos hmul

end SnarkBounds.DefectRatio
