module

public import Cubic.Basic
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected

@[expose] public section

/-! Cyclic shores: vertex sets whose induced subgraph contains a cycle, and the effect of
deleting a vertex of internal degree at most one. -/

namespace SimpleGraph

open Finset SimpleGraph

variable {V : Type*} [Fintype V] [DecidableEq V]

omit [Fintype V] [DecidableEq V] in
/-- A vertex set inducing a cycle is nonempty. -/
theorem cyclicShore_nonempty
    (G : SimpleGraph V) (X : Finset V)
    (hcyc : SimpleGraph.cyclicShore G X) : X.Nonempty := by
  classical
  unfold SimpleGraph.cyclicShore SimpleGraph.IsAcyclic at hcyc
  push Not at hcyc
  obtain ⟨u, _w, _hw⟩ := hcyc
  exact ⟨u.1, u.2⟩

/-- Removing a vertex with at most one neighbor in a vertex set that induces a
cycle leaves a vertex set that still induces a cycle. -/
theorem cyclicShore_erase_of_internal_degree_le_one
    (G : SimpleGraph V) [DecidableRel G.Adj] (X : Finset V) (v : V)
    (hcyc : SimpleGraph.cyclicShore G X)
    (hle : (G.neighborFinset v ∩ X).card ≤ 1) :
    SimpleGraph.cyclicShore G (X.erase v) := by
  classical
  by_cases hvX : v ∈ X
  · let H := G.induce (X : Set V)
    let x : ↥(X : Set V) := ⟨v, hvX⟩
    have hleaf : (H.neighborSet x).Subsingleton := by
      intro a ha b hb
      apply Subtype.ext
      apply Finset.card_le_one_iff.mp hle
      · simp only [Finset.mem_inter, SimpleGraph.mem_neighborFinset]
        exact ⟨ha, a.property⟩
      · simp only [Finset.mem_inter, SimpleGraph.mem_neighborFinset]
        exact ⟨hb, b.property⟩
    unfold SimpleGraph.cyclicShore SimpleGraph.IsAcyclic at hcyc ⊢
    push Not at hcyc ⊢
    obtain ⟨u, w, hw⟩ := hcyc
    have hxavoid : x ∉ w.support := by
      by_cases hux : x = u
      · subst u
        have hsnd : w.snd ∈ H.neighborSet x := by
          exact w.adj_snd hw.not_nil
        have hpen : w.penultimate ∈ H.neighborSet x := by
          exact (w.adj_penultimate hw.not_nil).symm
        have heq := hleaf hsnd hpen
        exact False.elim (hw.snd_ne_penultimate heq)
      · exact hw.1.1.notMem_support_of_subsingleton_neighborSet hux
          (by intro h; exact hux h) hleaf
    let wG := w.map (Embedding.induce (G := G) (X : Set V)).toHom
    have hwG : wG.IsCycle := by
      exact hw.map (Embedding.induce (G := G) (X : Set V)).injective
    have hsupport : ∀ z ∈ wG.support, z ∈ (X.erase v : Set V) := by
      intro z hz
      rw [Walk.support_map] at hz
      obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hz
      have hyX : (y : V) ∈ X := y.property
      have hyne : (y : V) ≠ v := by
        intro hEq
        apply hxavoid
        have hxy : y = x := Subtype.ext hEq
        exact hxy ▸ hy
      exact Finset.mem_erase.mpr ⟨hyne, hyX⟩
    let wSmall := wG.induce (X.erase v : Set V) hsupport
    have hwSmallMap : (wSmall.map
        (Embedding.induce (G := G) (X.erase v : Set V)).toHom).IsCycle := by
      rw [Walk.map_induce]
      exact hwG
    have hwSmall : wSmall.IsCycle := (Walk.isCycle_map_iff_of_injective
      (Embedding.induce (G := G) (X.erase v : Set V)).injective).mp hwSmallMap
    exact ⟨_, wSmall, hwSmall⟩
  · simpa [hvX] using hcyc

end SimpleGraph
