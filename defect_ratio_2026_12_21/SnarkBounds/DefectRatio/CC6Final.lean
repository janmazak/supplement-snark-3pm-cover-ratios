import SnarkBounds.DefectRatio.CC6CutBounds
import SnarkBounds.DefectRatio.CC6Cyclic
import SnarkBounds.DefectRatio.CC6Paper

/-!
# Section 9 of `defect_ratio.tex`, unconditional

Discharges the four template cut bounds of `lem:cc6cut` (proved by checked LRAT refutations in
`CC6CutBounds`) in `lem:cc6cyclic` and `thm:cc6interval`. Non-module file, because the LRAT
bridge files are non-module.
-/

namespace SnarkBounds.DefectRatio

open SimpleGraph CC6CutLRAT

/-- `lem:cc6cyclic`: `G(W)` is cubic, has girth `6` and cyclic connectivity exactly `6`. -/
theorem cc6_cyclic {k : Nat} [NeZero k] (W : Fin k → CC6Letter) :
    (cc6WordGraph W).IsCubic ∧ (cc6WordGraph W).girth = 6 ∧
      (cc6WordGraph W).CyclicallyExactly 6 :=
  cc6_cyclic_of_template_bounds W cc6_strip1_template_bound cc6_strip2_template_bound
    cc6_closure1_template_bound cc6_closure2_template_bound

/-- `thm:cc6interval`, the interval `[58/59, 1)`. -/
theorem cc6_paperInterval_final :
    ∀ p q : Nat, 0 < q → p < q → 59 * q ≤ 59 * p + q →
      RealizesRatioInfinitelyOften CC6PaperClass p q :=
  cc6_paperInterval cc6_strip1_template_bound cc6_strip2_template_bound
    cc6_closure1_template_bound cc6_closure2_template_bound

end SnarkBounds.DefectRatio

#print axioms SnarkBounds.DefectRatio.cc6_cyclic
#print axioms SnarkBounds.DefectRatio.cc6_paperInterval_final
#print axioms SnarkBounds.DefectRatio.CC6CutLRAT.cc6_closure2_template_bound
