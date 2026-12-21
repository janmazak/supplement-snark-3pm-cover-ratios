module

public import SnarkBounds.Boundary
public import Cubic.Basic

@[expose] public section


/-!
# Endpoint form of edge-boundary membership

This small extension is deliberately separate from `Boundary.lean`.  Concrete
construction proofs change frequently, while the foundational boundary module
has a large downstream dependency cone.
-/

open Finset SimpleGraph

namespace SnarkBounds

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Concrete construction proofs can reason about the two endpoint
coordinates without reopening the existential definition of `boundary`. -/
@[simp] lemma pair_mem_boundary_iff_adj (G : SimpleGraph V) [DecidableRel G.Adj]
    (X : Finset V) (u v : V) :
    s(u, v) ∈ SimpleGraph.edgeBoundary G X ↔
      G.Adj u v ∧ ((u ∈ X ∧ v ∉ X) ∨ (v ∈ X ∧ u ∉ X)) := by
  simp only [SimpleGraph.edgeBoundary, Finset.mem_filter, SimpleGraph.mem_edgeFinset]
  constructor
  · rintro ⟨huv, a, ha, b, hb, heq⟩
    rw [Sym2.eq_iff] at heq
    rcases heq with ⟨hua, hvb⟩ | ⟨hub, hva⟩
    · subst a
      subst b
      exact ⟨huv, Or.inl ⟨ha, hb⟩⟩
    · subst b
      subst a
      exact ⟨huv, Or.inr ⟨ha, hb⟩⟩
  · rintro ⟨huv, ⟨hu, hv⟩ | ⟨hv, hu⟩⟩
    · exact ⟨huv, u, hu, v, hv, rfl⟩
    · exact ⟨huv, v, hv, u, hu, Sym2.eq_swap⟩

end SnarkBounds
