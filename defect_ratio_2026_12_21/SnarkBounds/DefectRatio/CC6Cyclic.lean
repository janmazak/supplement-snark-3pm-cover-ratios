module

public import SnarkBounds.DefectRatio.CC6Girth
public import SnarkBounds.DefectRatio.CC6BoundaryAssembly
public import SnarkBounds.DefectRatio.CC6CutAssembly

/-!
# `lem:cc6cyclic`, reduced to the four finite cut bounds

For every nonempty circular word `W` over `{P6, N6}`, the graph `G(W) = cc6WordGraph W` is cubic,
has girth `6` and cyclic connectivity exactly `6`, provided the four finite template bounds of
`cl:cc6cut` hold (`CC6Strip1TemplateBound`, `CC6Strip2TemplateBound`,
`CC6Closure1TemplateBound`, `CC6Closure2TemplateBound`). Those four statements are about the two
fixed blocks only and are discharged by the finite certificates.
-/

@[expose] public section

namespace SnarkBounds.DefectRatio

open SimpleGraph

/-- `lem:cc6cyclic`, conditional on the four finite template bounds of `cl:cc6cut`. -/
theorem cc6_cyclic_of_template_bounds {k : Nat} [NeZero k] (W : Fin k → CC6Letter)
    (hs1 : CC6Strip1TemplateBound) (hs2 : CC6Strip2TemplateBound)
    (hc1 : CC6Closure1TemplateBound) (hc2 : CC6Closure2TemplateBound) :
    (cc6WordGraph W).IsCubic ∧ (cc6WordGraph W).girth = 6 ∧
      (cc6WordGraph W).CyclicallyExactly 6 :=
  ⟨cc6WordGraph_cubic W, cc6_girth_eq_six W,
    cc6_cyclicallyAtLeast_of_local_bounds W (cc6_egirth_eq_six W)
      (cc6_blockGraph_connected W) (cc6_blockGraph_isBridgeless W)
      (cc6_hstrip_of_template_bounds W hs1 hs2) (cc6_hclosure_of_template_bounds W hc1 hc2),
    cc6_exists_cyclicCut_six W⟩

end SnarkBounds.DefectRatio
