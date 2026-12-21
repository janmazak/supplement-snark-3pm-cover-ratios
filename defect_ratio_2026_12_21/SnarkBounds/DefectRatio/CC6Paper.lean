module

public import SnarkBounds.DefectRatio.CC6Cyclic
public import SnarkBounds.DefectRatio.CC6Defect
public import SnarkBounds.DefectRatio.CC6Interval

@[expose] public section

/-!
# Paper-form statement for `thm:cc6interval` (any non-empty word)

For a non-empty word `W` over `{P6, N6}` with `a = cc6CountP W` and `b = cc6CountN W`, the graph
`G(W) = cc6WordGraph W` is cubic, has girth `6`, is cyclically exactly `6`-edge-connected, has
`118 a + 58 b` vertices, colouring defect `3 a`, and coverage ratio
`m_3 = (59 a + 29 b - a) / (59 a + 29 b)`.

The cyclic part is conditional on the four finite template bounds of `cl:cc6cut`
(`cc6_cyclic_of_template_bounds`); the defect and ratio part is unconditional.
-/

namespace SnarkBounds.DefectRatio

open Finset SimpleGraph

/-- Vertex count and coverage ratio of `G(W)` for every non-empty word, including `a = 0`. -/
theorem cc6_paper_order_ratio {k : Nat} [NeZero k] (W : Fin k → CC6Letter) :
    Fintype.card (CC6WordVertex W) = 118 * cc6CountP W + 58 * cc6CountN W ∧
      CoverageRatioEq (cc6WordGraph W)
        (59 * cc6CountP W + 29 * cc6CountN W - cc6CountP W)
        (59 * cc6CountP W + 29 * cc6CountN W) :=
  ⟨cc6WordVertex_card W, cc6_coverage_ratio_all W⟩

/-- Paper form of `thm:cc6interval` for `G(W)`, conditional on the four template bounds. -/
theorem cc6_paperTheorem {k : Nat} [NeZero k] (W : Fin k → CC6Letter)
    (hs1 : CC6Strip1TemplateBound) (hs2 : CC6Strip2TemplateBound)
    (hc1 : CC6Closure1TemplateBound) (hc2 : CC6Closure2TemplateBound) :
    SnarkBounds.IsCubic (cc6WordGraph W) ∧
    (cc6WordGraph W).girth = 6 ∧
    (cc6WordGraph W).CyclicallyExactly 6 ∧
    Fintype.card (CC6WordVertex W) = 118 * cc6CountP W + 58 * cc6CountN W ∧
    ColouringDefectEq (cc6WordGraph W) (3 * cc6CountP W) ∧
    CoverageRatioEq (cc6WordGraph W)
      (59 * cc6CountP W + 29 * cc6CountN W - cc6CountP W)
      (59 * cc6CountP W + 29 * cc6CountN W) := by
  obtain ⟨hcub, hgirth, hcyc⟩ := cc6_cyclic_of_template_bounds W hs1 hs2 hc1 hc2
  obtain ⟨hV, hratio⟩ := cc6_paper_order_ratio W
  exact ⟨cc6WordGraph_isCubic_snark W, hgirth, hcyc, hV, cc6_defect W, hratio⟩

/-- Graph class of the interval statement: girth `6` and cyclic connectivity exactly `6`. -/
def CC6PaperClass : CubicGraphClass := fun G => G.girth = 6 ∧ G.CyclicallyExactly 6

/-- Interval statement of `thm:cc6interval`, conditional on the four template bounds: every
rational `p / q` in `[58 / 59, 1)` is realized infinitely often by graphs with girth `6` and
cyclic connectivity exactly `6`. -/
theorem cc6_paperInterval (hs1 : CC6Strip1TemplateBound) (hs2 : CC6Strip2TemplateBound)
    (hc1 : CC6Closure1TemplateBound) (hc2 : CC6Closure2TemplateBound) :
    ∀ p q : Nat, 0 < q → p < q → 59 * q ≤ 59 * p + q →
      RealizesRatioInfinitelyOften CC6PaperClass p q := by
  have hC : ∀ {k : Nat} [NeZero k] (W : Fin k → CC6Letter), CC6PaperClass (cc6WordGraph W) :=
    fun {k} _ W =>
      ⟨(cc6_cyclic_of_template_bounds W hs1 hs2 hc1 hc2).2.1,
        (cc6_cyclic_of_template_bounds W hs1 hs2 hc1 hc2).2.2⟩
  intro p q hq hpq h
  exact cc6_coverage_interval_of_word_class CC6PaperClass hC p q hq hpq (by rw [one_mul]; exact h)

end SnarkBounds.DefectRatio
