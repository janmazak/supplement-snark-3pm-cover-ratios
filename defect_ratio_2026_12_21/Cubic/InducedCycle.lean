module

public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.Combinatorics.SimpleGraph.Walk.Maps
public import Mathlib.Combinatorics.SimpleGraph.Paths

@[expose] public section

/-! # Induced subgraphs containing a cycle

* `indHom`: the inclusion of an induced subgraph is a homomorphism.
* `not_acyclic_induce_of_hom`: an injective homomorphism from a cyclic graph into the vertex set
  `S` makes the induced subgraph on `S` cyclic.
* `not_acyclic_induce_of_cycle`: a cycle of `G` supported in `S` makes `G[S]` cyclic. -/

namespace SimpleGraph

variable {V : Type*}

/-- Induced subgraph inclusion into the ambient graph is a homomorphism. -/
def indHom {G : SimpleGraph V} (s : Set V) : G.induce s →g G :=
  ⟨Subtype.val, fun h => h⟩

/-- A cyclic graph mapped injectively into an induced subgraph makes the induced subgraph cyclic. -/
theorem not_acyclic_induce_of_hom {U : Type*} {H : SimpleGraph U} {G : SimpleGraph V} (f : H →g G)
    (hf : Function.Injective f) (S : Set V) (hS : ∀ u, f u ∈ S) (hH : ¬ H.IsAcyclic) :
    ¬ (G.induce S).IsAcyclic := by
  intro hA
  apply hH
  intro v cyc hcyc
  let g : H →g G.induce S :=
    ⟨fun u => ⟨f u, hS u⟩, fun h => f.map_rel h⟩
  have hg : Function.Injective g := fun u v h => hf (congrArg Subtype.val h)
  exact hA (cyc.map g) (hcyc.map hg)

/-- A cycle of `G` whose vertices lie in `S` is a cycle of `G[S]`: `G[S]` is cyclic. -/
theorem not_acyclic_induce_of_cycle {G : SimpleGraph V} {a : V} (w : G.Walk a a)
    (hw : w.IsCycle) (S : Set V) (hS : ∀ x ∈ w.support, x ∈ S) :
    ¬ (G.induce S).IsAcyclic := by
  intro hA
  apply hA (w.induce S hS)
  have hm : ((w.induce S hS).map (SimpleGraph.Embedding.induce S).toHom).IsCycle := by
    rw [SimpleGraph.Walk.map_induce]
    exact hw
  exact (SimpleGraph.Walk.isCycle_map_iff_of_injective
    (SimpleGraph.Embedding.induce (G := G) S).injective).1 hm

end SimpleGraph
