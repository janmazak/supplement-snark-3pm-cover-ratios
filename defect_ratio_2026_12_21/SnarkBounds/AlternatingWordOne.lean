module

public import SnarkBounds.AlternatingWordOneBlock1
public import SnarkBounds.AlternatingWordOneBlock2
public import SnarkBounds.AlternatingWordOneBlock3
public import SnarkBounds.AlternatingWordOneBlock4

@[expose] public section


namespace SnarkBounds

/-!
# Fixed two-column alternating graph

Cubicity of `alternatingWordGraph 1` is checked one vertex at a time: the twenty
vertices (ten per column) are split over four block modules, each of which proves
the incidence counts of five vertices. This module assembles the blocks.
-/

lemma alternatingWordGraph_one_cubic :
    IsCubic (alternatingWordGraph 1 (by decide)) := by
  unfold IsCubic
  rintro ⟨i, x⟩
  fin_cases i
  · rcases x with k | u
    · fin_cases k
      · exact alternatingWordOne_incident_T_0
      · exact alternatingWordOne_incident_T_1
      · exact alternatingWordOne_incident_T_2
      · exact alternatingWordOne_incident_T_3
      · exact alternatingWordOne_incident_T_4
      · exact alternatingWordOne_incident_T_5
      · exact alternatingWordOne_incident_T_6
      · exact alternatingWordOne_incident_T_7
      · exact alternatingWordOne_incident_T_8
    · cases u
      exact alternatingWordOne_incident_T_unit
  · rcases x with k | u
    · fin_cases k
      · exact alternatingWordOne_incident_B_0
      · exact alternatingWordOne_incident_B_1
      · exact alternatingWordOne_incident_B_2
      · exact alternatingWordOne_incident_B_3
      · exact alternatingWordOne_incident_B_4
      · exact alternatingWordOne_incident_B_5
      · exact alternatingWordOne_incident_B_6
      · exact alternatingWordOne_incident_B_7
      · exact alternatingWordOne_incident_B_8
    · cases u
      exact alternatingWordOne_incident_B_unit

end SnarkBounds
