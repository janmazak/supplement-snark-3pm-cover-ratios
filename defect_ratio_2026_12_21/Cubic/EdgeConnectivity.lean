module

public import Cubic.Basic
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.EdgeConnectivity

@[expose] public section

/-! Finite-shore edge boundaries and Mathlib's edge-deletion connectivity.
This bridge is valid for arbitrary finite simple graphs. -/

namespace SimpleGraph

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Every nontrivial shore has at least `k` crossing edges exactly when `G` is `k`-edge-connected. -/
theorem edgeBoundaryAtLeast_iff_isEdgeConnected
    (G : SimpleGraph V) [DecidableRel G.Adj] (k : ℕ) :
    EdgeBoundaryAtLeast G k ↔ G.IsEdgeConnected k := by
  classical
  constructor
  · intro h u v s hs
    by_contra huv
    let X : Finset V := Finset.univ.filter fun w => (G.deleteEdges s).Reachable u w
    have memX (w : V) : w ∈ X ↔ (G.deleteEdges s).Reachable u w := by
      simp [X]
    have huX : u ∈ X := (memX u).2 .rfl
    have hvX : v ∈ Finset.univ \ X := by simp [memX, huv]
    have hsub : (edgeBoundary G X : Set (Sym2 V)) ⊆ s := by
      intro e he
      obtain ⟨heG, a, ha, b, hb, rfl⟩ := Finset.mem_filter.mp he
      by_contra habs
      have habG : G.Adj a b := SimpleGraph.mem_edgeFinset.mp heG
      have hab : (G.deleteEdges s).Adj a b := by
        exact deleteEdges_adj.mpr ⟨habG, habs⟩
      exact hb ((memX b).2 (((memX a).1 ha).trans hab.reachable))
    have hsmall : (edgeBoundary G X).card < k := by
      have henc := lt_of_le_of_lt (Set.encard_mono hsub) hs
      simpa using henc
    exact (Nat.not_lt_of_ge (h X ⟨u, huX⟩ ⟨v, hvX⟩)) hsmall
  · intro h X hX hXc
    by_contra! hsmall
    obtain ⟨u, hu⟩ := hX
    obtain ⟨v, hv⟩ := hXc
    have hvnot : v ∉ X := (Finset.mem_sdiff.mp hv).2
    let H := G.deleteEdges (edgeBoundary G X : Set (Sym2 V))
    have hclosed : ∀ a b, H.Adj a b → a ∈ X → b ∈ X := by
      intro a b hab ha
      by_contra hb
      have hd := deleteEdges_adj.mp hab
      apply hd.2
      exact Finset.mem_filter.mpr
        ⟨SimpleGraph.mem_edgeFinset.mpr hd.1, a, ha, b, hb, rfl⟩
    have hreach : H.Reachable u v := h u v (by simpa using hsmall)
    obtain ⟨p⟩ := hreach
    have preserves : ∀ {a b}, H.Walk a b → a ∈ X → b ∈ X := by
      intro a b p
      induction p with
      | nil => exact id
      | @cons a b c hab p ih => exact fun ha => ih (hclosed a b hab ha)
    exact hvnot (preserves p hu)

end SimpleGraph
