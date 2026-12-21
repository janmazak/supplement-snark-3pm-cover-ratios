module

public import SnarkBounds.Conjectures
public import SnarkBounds.CC4VertexSums

@[expose] public section

namespace SnarkBounds

open Finset SimpleGraph Cubic.Matching

variable {V : Type*} [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]

theorem cc4_factor_edges (F : PerfectMatchingEdges G) :
    (twoFactorGraph (G.edgeFinset \ F.val)).edgeFinset = G.edgeFinset \ F.val := by
  ext e
  induction e using Sym2.ind with
  | _ u v =>
    rw [mem_edgeFinset]
    change (s(u,v) ∈ G.edgeFinset \ F.val ∧ u ≠ v) ↔ _
    exact ⟨And.left, fun he => ⟨he, G.ne_of_adj (mem_edgeFinset.mp (mem_sdiff.mp he).1)⟩⟩

theorem cc4_factor_degree (hC : IsCubic G) (F : PerfectMatchingEdges G) (v : V) :
    (twoFactorGraph (G.edgeFinset \ F.val)).degree v = 2 := by
  rw [← SimpleGraph.incident_card_eq_degree (twoFactorGraph (G.edgeFinset \ F.val)) v]
  have hi : incident (twoFactorGraph (G.edgeFinset \ F.val)) v = incident G v \ F.val := by
    ext e
    simp only [incident, cc4_factor_edges G F, mem_filter, mem_sdiff]
    tauto
  rw [hi]
  exact cc4_incident_missing G hC F v

end SnarkBounds
