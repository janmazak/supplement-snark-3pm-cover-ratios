module

public import SnarkBounds.DefectRatio.CC5Interval
public import SnarkBounds.DefectRatio.CC5DefectGeneral

@[expose] public section

/-!
# Paper-form statement for `thm:cc5interval` (any non-empty word)

For a non-empty word `w`, the graph `D(cc5RepL w)` of the 12-fold repetition of `w` is
cubic, of girth `5`, cyclically exactly `5`-edge-connected, and has
`m_3 = (27 a + 5 b - 2 a) / (27 a + 5 b)` with `a = cc5CountP w`, `b = cc5CountC w`.
-/

namespace SnarkBounds.DefectRatio

open Finset SimpleGraph

/-- Coverage ratio of `D(cc5RepL w)`: `m_3 = (27 a + 5 b - 2 a) / (27 a + 5 b)`. -/
theorem cc5_coverage_ratio_repL {L : Nat} [NeZero L] (w : Fin L → CC5Letter) :
    CoverageRatioEq (cc5WordGraph (cc5RepL w))
      ((27 * cc5CountP w + 5 * cc5CountC w) - 2 * cc5CountP w)
      (27 * cc5CountP w + 5 * cc5CountC w) := by
  have hL := NeZero.pos L
  obtain ⟨hpm, hcov⟩ := cc5_defect_general w
  refine ⟨hpm, ?_⟩
  have hcub := cc5WordGraph_cubic (cc5RepL w)
  have hedge := cubic_edge_count _ hcub
  rw [cc5WordVertex_card, cc5CountP_repL w, cc5CountC_repL w] at hedge
  have hP : cc5CountP (cc5RepL w) = 12 * cc5CountP w := cc5CountP_repL w
  have hE : (cc5WordGraph (cc5RepL w)).edgeFinset.card =
      18 * (27 * cc5CountP w + 5 * cc5CountC w) := by omega
  rw [hcov, hE, hP]
  zify [show 3 * (12 * cc5CountP w) ≤ 18 * (27 * cc5CountP w + 5 * cc5CountC w) by omega,
    show 2 * cc5CountP w ≤ 27 * cc5CountP w + 5 * cc5CountC w by omega]
  ring

/-- Paper form of `thm:cc5interval` for the repetition `D(cc5RepL w)` of a non-empty word:
cubic, girth `5`, cyclic edge-connectivity exactly `5`, and the coverage ratio formula. -/
theorem cc5_paperTheorem {L : Nat} [NeZero L] (w : Fin L → CC5Letter) :
    IsCubic (cc5WordGraph (cc5RepL w)) ∧
    (cc5WordGraph (cc5RepL w)).girth = 5 ∧
    (cc5WordGraph (cc5RepL w)).CyclicallyExactly 5 ∧
    CoverageRatioEq (cc5WordGraph (cc5RepL w))
      ((27 * cc5CountP w + 5 * cc5CountC w) - 2 * cc5CountP w)
      (27 * cc5CountP w + 5 * cc5CountC w) := by
  have hL := NeZero.pos L
  refine ⟨cc5WordGraph_cubic (cc5RepL w), ?_, ?_, cc5_coverage_ratio_repL w⟩
  · exact cc5_girth_five (n := 6 * L) (by omega) (cc5RepL w)
  · exact cc5_cyclicallyExactly_five (n := 6 * L) (by omega) (cc5RepL w)

/-- `thm:cc5interval` in full: the interval statement together with the repetition
family for any non-empty word. -/
theorem cc5_paperTheorem_all {L : Nat} [NeZero L] (w : Fin L → CC5Letter) :
    (IsCubic (cc5WordGraph (cc5RepL w)) ∧
      (cc5WordGraph (cc5RepL w)).girth = 5 ∧
      (cc5WordGraph (cc5RepL w)).CyclicallyExactly 5 ∧
      CoverageRatioEq (cc5WordGraph (cc5RepL w))
        ((27 * cc5CountP w + 5 * cc5CountC w) - 2 * cc5CountP w)
        (27 * cc5CountP w + 5 * cc5CountC w)) ∧
    (∀ p q : Nat, 0 < q → p < q → 27 * q ≤ 27 * p + 2 * q →
      RealizesRatioInfinitelyOften IsGirth5CC5 p q) :=
  ⟨cc5_paperTheorem w, cc5_interval_realizes⟩

end SnarkBounds.DefectRatio
