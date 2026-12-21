module

public import SnarkBounds.MacroGraphProperties
public import SnarkBounds.BridgelessPerfectMatching

@[expose] public section


/-!
# Cubicity of the fixed two-column alternating graph, block 3 of 4

Incidence counts of five vertices of `alternatingWordGraph 1`. Each is the
neighbour count of a vertex, read by kernel evaluation. The assembly that
covers all twenty vertices is in `SnarkBounds.AlternatingWordOne`.
-/

namespace SnarkBounds

set_option maxHeartbeats 2000000

lemma alternatingWordOne_incident_B_0 :
    (SimpleGraph.incident (alternatingWordGraph 1 (by decide)) ⟨1, Sum.inl 0⟩).card = 3 := by
  rw [← degree_eq_card_incident, ← SimpleGraph.card_neighborFinset_eq_degree,
    SimpleGraph.neighborFinset_eq_filter]
  decide +kernel

lemma alternatingWordOne_incident_B_1 :
    (SimpleGraph.incident (alternatingWordGraph 1 (by decide)) ⟨1, Sum.inl 1⟩).card = 3 := by
  rw [← degree_eq_card_incident, ← SimpleGraph.card_neighborFinset_eq_degree,
    SimpleGraph.neighborFinset_eq_filter]
  decide +kernel

lemma alternatingWordOne_incident_B_2 :
    (SimpleGraph.incident (alternatingWordGraph 1 (by decide)) ⟨1, Sum.inl 2⟩).card = 3 := by
  rw [← degree_eq_card_incident, ← SimpleGraph.card_neighborFinset_eq_degree,
    SimpleGraph.neighborFinset_eq_filter]
  decide +kernel

lemma alternatingWordOne_incident_B_3 :
    (SimpleGraph.incident (alternatingWordGraph 1 (by decide)) ⟨1, Sum.inl 3⟩).card = 3 := by
  rw [← degree_eq_card_incident, ← SimpleGraph.card_neighborFinset_eq_degree,
    SimpleGraph.neighborFinset_eq_filter]
  decide +kernel

lemma alternatingWordOne_incident_B_4 :
    (SimpleGraph.incident (alternatingWordGraph 1 (by decide)) ⟨1, Sum.inl 4⟩).card = 3 := by
  rw [← degree_eq_card_incident, ← SimpleGraph.card_neighborFinset_eq_degree,
    SimpleGraph.neighborFinset_eq_filter]
  decide +kernel

end SnarkBounds
