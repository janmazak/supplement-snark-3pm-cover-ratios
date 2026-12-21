module

public import SnarkBounds.MacroGraphProperties
public import SnarkBounds.BridgelessPerfectMatching

@[expose] public section


/-!
# Cubicity of the fixed two-column alternating graph, block 4 of 4

Incidence counts of five vertices of `alternatingWordGraph 1`. Each is the
neighbour count of a vertex, read by kernel evaluation. The assembly that
covers all twenty vertices is in `SnarkBounds.AlternatingWordOne`.
-/

namespace SnarkBounds

set_option maxHeartbeats 2000000

lemma alternatingWordOne_incident_B_5 :
    (SimpleGraph.incident (alternatingWordGraph 1 (by decide)) ⟨1, Sum.inl 5⟩).card = 3 := by
  rw [← degree_eq_card_incident, ← SimpleGraph.card_neighborFinset_eq_degree,
    SimpleGraph.neighborFinset_eq_filter]
  decide +kernel

lemma alternatingWordOne_incident_B_6 :
    (SimpleGraph.incident (alternatingWordGraph 1 (by decide)) ⟨1, Sum.inl 6⟩).card = 3 := by
  rw [← degree_eq_card_incident, ← SimpleGraph.card_neighborFinset_eq_degree,
    SimpleGraph.neighborFinset_eq_filter]
  decide +kernel

lemma alternatingWordOne_incident_B_7 :
    (SimpleGraph.incident (alternatingWordGraph 1 (by decide)) ⟨1, Sum.inl 7⟩).card = 3 := by
  rw [← degree_eq_card_incident, ← SimpleGraph.card_neighborFinset_eq_degree,
    SimpleGraph.neighborFinset_eq_filter]
  decide +kernel

lemma alternatingWordOne_incident_B_8 :
    (SimpleGraph.incident (alternatingWordGraph 1 (by decide)) ⟨1, Sum.inl 8⟩).card = 3 := by
  rw [← degree_eq_card_incident, ← SimpleGraph.card_neighborFinset_eq_degree,
    SimpleGraph.neighborFinset_eq_filter]
  decide +kernel

lemma alternatingWordOne_incident_B_unit :
    (SimpleGraph.incident (alternatingWordGraph 1 (by decide)) ⟨1, Sum.inr ()⟩).card = 3 := by
  rw [← degree_eq_card_incident, ← SimpleGraph.card_neighborFinset_eq_degree,
    SimpleGraph.neighborFinset_eq_filter]
  decide +kernel

end SnarkBounds
