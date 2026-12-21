module

public import SnarkBounds.DefectRatio.Interpolation
public import SnarkBounds.DefectRatio.CC6Defect

@[expose] public section

/-!
# Realizing rational ratios in `[58/59, 1)` by the words `G(W)` (arithmetic part of `thm:cc6interval`)

Combines:
- `cc6_coverage_ratio_all`: `m_3(G(W)) = (59 a + 29 b - a) / (59 a + 29 b)` for
  every nonempty word, including `a = 0`;
- `cc6WordVertex_card` and `cc6WordGraph_cubic`: `|V(G(W))| = 118 a + 58 b` and cubicity;
- `interpolation_lemma` (`alpha = 59, beta = 29, delta = 1`).

This module does NOT prove the cyclic-connectivity-`6` and girth-`6` part of
`thm:cc6interval` (`lem:cc6cyclic`). The graph class below is therefore only
`IsCubic`, so `cc6_coverage_interval_cubic` is the coverage and cubicity part of the
paper's statement, not the full statement.
-/

namespace SnarkBounds.DefectRatio

open Finset SimpleGraph

/-- Class predicate used here: cubic graphs (cyclic connectivity and girth not included). -/
def IsCubicClassCC6 : CubicGraphClass := fun G => IsCubic G

/-- `cc6WordGraph W` is cubic in the sense of `SnarkBounds.IsCubic` (each vertex has
`SimpleGraph.incident` of size `3`), from the `SimpleGraph.IsCubic` (degree `3`) statement of
`cc6WordGraph_cubic`. -/
theorem cc6WordGraph_isCubic_snark {k : Nat} [NeZero k] (W : Fin k → CC6Letter) :
    SnarkBounds.IsCubic (cc6WordGraph W) := by
  intro v
  have h := cc6WordGraph_cubic W v
  rw [← SimpleGraph.card_incidenceFinset_eq_degree, SimpleGraph.incidenceFinset_eq_filter] at h
  exact h

/-- Every rational `p / q` in `[58 / 59, 1)` (written `0 < q`, `p < q`, `59 * q ≤ 59 * p + q`)
is realized infinitely often in any class containing every `cc6WordGraph W`. The word graphs
are also proved cubic, as required by `RealizesRatioInfinitelyOften`. -/
theorem cc6_coverage_interval_of_word_class (C : CubicGraphClass)
    (hC : ∀ {k : Nat} [NeZero k] (W : Fin k → CC6Letter), C (cc6WordGraph W)) :
    ∀ p q : Nat, 0 < q → p < q → 59 * q ≤ 59 * p + 1 * q →
      RealizesRatioInfinitelyOften C p q := by
  refine interpolation_lemma C 59 29 1 (by decide) (by decide) (by decide) ?_
  intro a b ha N
  let t : Nat := N + 1
  let k : Nat := t * (a + b)
  have hk_pos : 0 < k := Nat.mul_pos (Nat.succ_pos N) (by omega)
  have : NeZero k := ⟨by omega⟩
  let w : Fin k → CC6Letter := fun i =>
    if i.val < t * a then .P else .N
  have hwa : cc6CountP w = t * a := by
    unfold cc6CountP
    have hfilt : (univ.filter fun i : Fin k => w i = .P) =
        univ.filter fun i : Fin k => i.val < t * a := by
      ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, w]; split_ifs with h <;> simp [h]
    rw [hfilt]
    have hle : t * a ≤ k := by dsimp [k]; nlinarith
    have hsub : (univ.filter fun i : Fin k => i.val < t * a) =
        (univ : Finset (Fin (t * a))).map
          ⟨fun m => ⟨m.val, lt_of_lt_of_le m.isLt hle⟩,
           fun m1 m2 h => Fin.ext (by simpa using congrArg Fin.val h)⟩ := by
      ext i
      simp only [mem_filter, mem_univ, true_and, mem_map]
      constructor
      · intro hi; exact ⟨⟨i.val, hi⟩, Fin.ext rfl⟩
      · rintro ⟨m, rfl⟩; exact m.isLt
    rw [hsub, card_map, card_fin]
  have hwb : cc6CountN w = t * b := by
    have htot := cc6CountP_add_countN w
    rw [hwa] at htot
    have hk_eq : k = t * a + t * b := by dsimp [k]; ring
    omega
  let W := w
  refine ⟨CC6WordVertex W, inferInstance, inferInstance, cc6WordGraph W, inferInstance, ?_, ?_, ?_, ?_⟩
  · rw [cc6WordVertex_card, hwa, hwb]
    have hta : t ≤ t * a := Nat.le_mul_of_pos_right t ha
    have hNt : N < t := Nat.lt_succ_self N
    nlinarith [Nat.zero_le (t * b)]
  · exact cc6WordGraph_isCubic_snark W
  · exact hC W
  · obtain ⟨M0, hcov⟩ := cc6_coverage_ratio_all W
    rw [hwa, hwb] at hcov
    refine ⟨M0, ?_⟩
    have hm_pos : 0 < t := Nat.succ_pos N
    have hden_eq : 59 * (t * a) + 29 * (t * b) = t * (59 * a + 29 * b) := by ring
    have hnum_eq : 59 * (t * a) + 29 * (t * b) - t * a = t * (59 * a + 29 * b - a) := by
      have hale : a ≤ 59 * a + 29 * b := by omega
      zify [hale, show t * a ≤ 59 * (t * a) + 29 * (t * b) by omega]
      ring
    rw [hnum_eq, hden_eq] at hcov
    have hmul : t * ((59 * a + 29 * b) * maxCovered (cc6WordGraph W) 3) =
        t * ((59 * a + 29 * b - a) * (cc6WordGraph W).edgeFinset.card) := by
      calc
        t * ((59 * a + 29 * b) * maxCovered (cc6WordGraph W) 3)
            = t * (59 * a + 29 * b) * maxCovered (cc6WordGraph W) 3 := by ring
        _ = t * (59 * a + 29 * b - a) * (cc6WordGraph W).edgeFinset.card := hcov
        _ = t * ((59 * a + 29 * b - a) * (cc6WordGraph W).edgeFinset.card) := by ring
    rw [one_mul]
    exact Nat.eq_of_mul_eq_mul_left hm_pos hmul

/-- The cubic-only interval statement, obtained by specializing the generic word-class result. -/
theorem cc6_coverage_interval_cubic :
    ∀ p q : Nat, 0 < q → p < q → 59 * q ≤ 59 * p + 1 * q →
      RealizesRatioInfinitelyOften IsCubicClassCC6 p q := by
  apply cc6_coverage_interval_of_word_class IsCubicClassCC6
  intro k _ W
  exact cc6WordGraph_isCubic_snark W

end SnarkBounds.DefectRatio
