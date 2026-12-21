import SnarkBounds.DefectRatio.CC6BoundaryAssembly
import SnarkBounds.DefectRatio.CC6CutLRAT.Common
import SnarkBounds.DefectRatio.CC6CutLRAT.s1P.Refute
import SnarkBounds.DefectRatio.CC6CutLRAT.s1N.Refute
import SnarkBounds.DefectRatio.CC6CutLRAT.c1P.Refute
import SnarkBounds.DefectRatio.CC6CutLRAT.c1N.Refute
import SnarkBounds.DefectRatio.CC6CutLRAT.s2PP.Refute
import SnarkBounds.DefectRatio.CC6CutLRAT.s2PN.Refute
import SnarkBounds.DefectRatio.CC6CutLRAT.s2NP.Refute
import SnarkBounds.DefectRatio.CC6CutLRAT.s2NN.Refute
import SnarkBounds.DefectRatio.CC6CutLRAT.c2PP.Refute
import SnarkBounds.DefectRatio.CC6CutLRAT.c2PN.Refute
import SnarkBounds.DefectRatio.CC6CutLRAT.c2NP.Refute
import SnarkBounds.DefectRatio.CC6CutLRAT.c2NN.Refute

/-!
# The four CC6 template bounds, from the LRAT refutations of the template cut CNFs

Each Prop of `CC6BoundaryAssembly` is proved  by a case split on the letters and the template
bound of `CC6CutLRAT.Common` (`cut_bound_open` for strips, `cut_bound_closed` for closures)
applied to the corresponding unsatisfiable DIMACS formula.
-/

namespace SnarkBounds.DefectRatio.CC6CutLRAT

open SnarkBounds.DefectRatio Finset

theorem cc6_strip1_template_bound : CC6Strip1TemplateBound := by
  intro L T hT
  cases L
  · exact cut_bound_open _ _ s1P.not_sat T hT
  · exact cut_bound_open _ _ s1N.not_sat T hT

theorem cc6_strip2_template_bound : CC6Strip2TemplateBound := by
  intro L R S hS
  cases L <;> cases R
  · exact cut_bound_open _ _ s2PP.not_sat S hS
  · exact cut_bound_open _ _ s2PN.not_sat S hS
  · exact cut_bound_open _ _ s2NP.not_sat S hS
  · exact cut_bound_open _ _ s2NN.not_sat S hS

theorem cc6_closure1_template_bound : CC6Closure1TemplateBound := by
  intro L T hT hc
  cases L
  · exact cut_bound_closed _ _ c1P.not_sat T hT hc
  · exact cut_bound_closed _ _ c1N.not_sat T hT hc

theorem cc6_closure2_template_bound : CC6Closure2TemplateBound := by
  intro L R S hS hc
  cases L <;> cases R
  · exact cut_bound_closed _ _ c2PP.not_sat S hS hc
  · exact cut_bound_closed _ _ c2PN.not_sat S hS hc
  · exact cut_bound_closed _ _ c2NP.not_sat S hS hc
  · exact cut_bound_closed _ _ c2NN.not_sat S hS hc

end SnarkBounds.DefectRatio.CC6CutLRAT
