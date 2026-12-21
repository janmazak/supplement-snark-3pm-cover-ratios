module

public import Cubic.Basic
public import Mathlib.Combinatorics.SimpleGraph.Maps
public import Mathlib.Combinatorics.SimpleGraph.Acyclic

@[expose] public section


/-!
# Isomorphism invariance of simple-graph cyclic connectivity

`SimpleGraph.CyclicallyAtLeast` (Cubic.Basic) quantifies over finsets of vertices. For an
isomorphism `φ : G ≃g H` of simple graphs on finite vertex types, the preimage
`univ.filter (φ · ∈ X')` of a finset `X'` is a cyclic cut of `G` exactly when `X'` is a cyclic cut
of `H`: the shores correspond through `SimpleGraph.Iso.induce` and `Iso.isAcyclic_iff`, and the
boundary edges correspond through `Sym2.map`. Hence:

* `SimpleGraph.cyclicallyAtLeast_of_iso`: cyclic connectivity transfers along an isomorphism;
* `SimpleGraph.cyclicallyAtLeast_iff_of_iso`: the equivalence.

This is the transport needed to compare the simple-graph view of a multigraph with its simple
graph (`ofSimpleGraph`).
-/

namespace SimpleGraph

variable {V W : Type*} [Fintype V] [Fintype W] [DecidableEq V] [DecidableEq W]

variable (G : SimpleGraph V) [DecidableRel G.Adj] (H : SimpleGraph W) [DecidableRel H.Adj]

omit [Fintype W] [DecidableEq V] [DecidableRel G.Adj] [DecidableRel H.Adj] in
theorem nonempty_filter_iff (φ : G ≃g H) (X' : Finset W) :
    (Finset.univ.filter (fun v => φ v ∈ X')).Nonempty ↔ X'.Nonempty := by
  constructor
  · rintro ⟨v, hv⟩
    exact ⟨φ v, (Finset.mem_filter.1 hv).2⟩
  · rintro ⟨w, hw⟩
    exact ⟨φ.symm w, Finset.mem_filter.2 ⟨Finset.mem_univ _, by simpa using hw⟩⟩

omit [Fintype W] [DecidableEq V] [DecidableRel G.Adj] [DecidableRel H.Adj] in
theorem cyclicShore_filter_iff (φ : G ≃g H) (X' : Finset W) :
    cyclicShore G (Finset.univ.filter (fun v => φ v ∈ X')) ↔ cyclicShore H X' := by
  unfold cyclicShore
  have hbij : Set.BijOn φ ((Finset.univ.filter (fun v => φ v ∈ X') : Finset V) : Set V)
      ((X' : Finset W) : Set W) := by
    refine ⟨?_, φ.injective.injOn, ?_⟩
    · intro v hv
      simpa using hv
    · intro w hw
      exact ⟨φ.symm w, by simpa using hw, by simp⟩
  exact not_congr (Iso.isAcyclic_iff (φ.induce hbij))

theorem card_edgeBoundary_filter_eq (φ : G ≃g H) (X' : Finset W) :
    (edgeBoundary G (Finset.univ.filter (fun v => φ v ∈ X'))).card =
      (edgeBoundary H X').card := by
  refine Finset.card_nbij' (Sym2.map φ) (Sym2.map φ.symm) ?_ ?_ ?_ ?_
  · intro e he
    unfold edgeBoundary at he ⊢
    rw [Finset.mem_coe, Finset.mem_filter, mem_edgeFinset] at he ⊢
    obtain ⟨hE, u, hu, w, hw, rfl⟩ := he
    rw [Sym2.map_mk, mem_edgeSet]
    refine ⟨?_, φ u, (Finset.mem_filter.1 hu).2, φ w,
      fun h => hw (Finset.mem_filter.2 ⟨Finset.mem_univ _, h⟩), rfl⟩
    exact (φ.map_adj_iff).2 ((mem_edgeSet _).1 hE)
  · intro f hf
    unfold edgeBoundary at hf ⊢
    rw [Finset.mem_coe, Finset.mem_filter, mem_edgeFinset] at hf ⊢
    obtain ⟨hE, u, hu, w, hw, rfl⟩ := hf
    rw [Sym2.map_mk, mem_edgeSet]
    refine ⟨?_, φ.symm u, Finset.mem_filter.2 ⟨Finset.mem_univ _, by simpa using hu⟩,
      φ.symm w, fun h => hw (by simpa using (Finset.mem_filter.1 h).2), rfl⟩
    exact (φ.symm.map_adj_iff).2 ((mem_edgeSet _).1 hE)
  · intro e _
    simp [Sym2.map_map]
  · intro f _
    simp [Sym2.map_map]

omit [DecidableRel G.Adj] [DecidableRel H.Adj] in
/-- Cut-transport: the preimage of a cyclic cut is a cyclic cut. -/
theorem isCyclicCut_filter_of_iso (φ : G ≃g H) (X' : Finset W) (hX' : IsCyclicCut H X') :
    IsCyclicCut G (Finset.univ.filter (fun v => φ v ∈ X')) := by
  obtain ⟨h1, h2, h3, h4⟩ := hX'
  have hc : (Finset.univ \ Finset.univ.filter (fun v => φ v ∈ X')) =
      Finset.univ.filter (fun v => φ v ∈ (Finset.univ \ X')) := by
    ext v
    simp
  refine ⟨(nonempty_filter_iff G H φ X').2 h1, ?_,
    (cyclicShore_filter_iff G H φ X').2 h3, ?_⟩
  · rw [hc]
    exact (nonempty_filter_iff G H φ _).2 h2
  · rw [hc]
    exact (cyclicShore_filter_iff G H φ _).2 h4

/-- Cyclic connectivity transfers along an isomorphism of simple graphs on finite types. -/
theorem cyclicallyAtLeast_of_iso (φ : G ≃g H) {k : ℕ} (h : CyclicallyAtLeast G k) :
    CyclicallyAtLeast H k := by
  intro X' hX'
  have h' := h _ (isCyclicCut_filter_of_iso G H φ X' hX')
  rwa [card_edgeBoundary_filter_eq G H φ X'] at h'

/-- Cyclic connectivity is invariant under isomorphism of simple graphs on finite types. -/
theorem cyclicallyAtLeast_iff_of_iso (φ : G ≃g H) (k : ℕ) :
    CyclicallyAtLeast G k ↔ CyclicallyAtLeast H k :=
  ⟨cyclicallyAtLeast_of_iso G H φ, cyclicallyAtLeast_of_iso H G φ.symm⟩

end SimpleGraph
