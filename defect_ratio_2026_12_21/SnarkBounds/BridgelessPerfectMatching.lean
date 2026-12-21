module

public import SnarkBounds.StructuralBoundary
public import Cubic.Multigraph.Petersen
public import Cubic.Multigraph.Matching
public import Cubic.Multigraph.OfSimpleGraphView
public import Cubic.Basic
public import Cubic.Matching.External.Edmonds

@[expose] public section


/-!
# Perfect matchings of connected bridgeless cubic graphs

Petersen's theorem for the simple graphs of the consumer. The shared multigraph theorem
`Graph.exists_isPerfectMatching_of_isBridgeless` is applied to the simple-graph view
`Graph.ofSimpleGraph G`, whose bridgelessness follows from connectivity and the absence of bridges.
Connectivity is needed: a cut with no crossing edge violates `Graph.IsBridgeless`.
-/

namespace SnarkBounds

open SimpleGraph Finset

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Degree of a vertex in a simple graph as the size of its incident edge finset. -/
lemma degree_eq_card_incident (G : SimpleGraph V) [DecidableRel G.Adj] (v : V) :
    G.degree v = (SimpleGraph.incident G v).card := by
  rw [← SimpleGraph.card_incidenceFinset_eq_degree]
  congr 1
  ext e
  rw [SimpleGraph.mem_incidenceFinset]
  simp only [SimpleGraph.incident, Finset.mem_filter, SimpleGraph.mem_edgeFinset]
  exact Iff.rfl

/-- Our cubic predicate is the shared `SimpleGraph.IsCubic`. -/
lemma isCubic_shared_of_isCubic (G : SimpleGraph V) [DecidableRel G.Adj] (hC : SnarkBounds.IsCubic G) :
    SimpleGraph.IsCubic G := fun v => by
  rw [degree_eq_card_incident]
  exact hC v

omit [Fintype V] in
/-- A walk from inside a finite set `X` to outside it crosses an edge of `X`. -/
lemma adj_crossing_of_walk (G : SimpleGraph V) {X : Finset V} {u v : V} (p : G.Walk u v)
    (hu : u ∈ X) (hv : v ∉ X) : ∃ a b, G.Adj a b ∧ a ∈ X ∧ b ∉ X := by
  induction p with
  | nil => exact absurd hu hv
  | @cons a b c h p ih =>
    by_cases hb : b ∈ X
    · exact ih hb hv
    · exact ⟨a, b, h, hu, hb⟩

/-- In a connected graph, a nonempty proper finite vertex set has a boundary edge. -/
lemma edgeBoundary_nonempty_of_connected (G : SimpleGraph V) [DecidableRel G.Adj]
    (hconn : G.Connected) {X : Finset V} (hX : X.Nonempty) (hXc : (univ \ X).Nonempty) :
    (G.edgeBoundary X).Nonempty := by
  obtain ⟨x, hx⟩ := hX
  obtain ⟨y, hy⟩ := hXc
  obtain ⟨p⟩ := hconn.preconnected x y
  have hyX : y ∉ X := (Finset.mem_sdiff.mp hy).2
  obtain ⟨a, b, hab, ha, hb⟩ := adj_crossing_of_walk G p hx hyX
  exact ⟨s(a, b), Finset.mem_filter.mpr ⟨G.mem_edgeFinset.mpr (G.mem_edgeSet.mpr hab), a, ha, b, hb, rfl⟩⟩

omit [Fintype V] in
/-- Along a walk avoiding the single boundary edge `e`, membership in `X` is preserved. -/
lemma mem_of_walk_avoiding {G : SimpleGraph V} {X : Finset V} {e : Sym2 V}
    (hcross : ∀ x y, G.Adj x y → x ∈ X → y ∉ X → s(x, y) = e) {u v : V}
    (p : (G.deleteEdges {e}).Walk u v) (hu : u ∈ X) : v ∈ X := by
  induction p with
  | nil => exact hu
  | @cons a b c h p ih =>
    rw [SimpleGraph.deleteEdges_adj] at h
    apply ih
    by_contra hb
    have hae : s(a, b) = e := hcross a b h.1 hu hb
    exact h.2 (by rw [hae]; exact Set.mem_singleton e)

/-- Petersen's connectivity hypothesis: a connected graph without bridges has at least two boundary
edges across every nonempty proper finite vertex set. -/
lemma two_le_edgeBoundary_card (G : SimpleGraph V) [DecidableRel G.Adj] (hconn : G.Connected)
    (hb : SimpleGraph.HasNoBridge G) {X : Finset V} (hX : X.Nonempty) (hXc : (univ \ X).Nonempty) :
    2 ≤ (G.edgeBoundary X).card := by
  by_contra hlt
  have hlt' : (G.edgeBoundary X).card < 2 := not_le.mp hlt
  obtain ⟨e₀, he₀⟩ := edgeBoundary_nonempty_of_connected G hconn hX hXc
  have hcard : (G.edgeBoundary X).card = 1 := by
    have := Finset.card_pos.mpr ⟨e₀, he₀⟩
    omega
  obtain ⟨e, he⟩ := Finset.card_eq_one.mp hcard
  have heb : e ∈ G.edgeBoundary X := by
    rw [he]
    exact Finset.mem_singleton_self e
  obtain ⟨hemem, u, hu, w, hw, rfl⟩ := Finset.mem_filter.mp heb
  have hcross : ∀ x y, G.Adj x y → x ∈ X → y ∉ X → s(x, y) = s(u, w) := by
    intro x y hxy hx hy
    have hmem : s(x, y) ∈ G.edgeBoundary X :=
      Finset.mem_filter.mpr ⟨G.mem_edgeFinset.mpr (G.mem_edgeSet.mpr hxy), x, hx, y, hy, rfl⟩
    rw [he, Finset.mem_singleton] at hmem
    exact hmem
  apply hb s(u, w) hemem
  rw [SimpleGraph.isBridge_iff]
  rintro ⟨p⟩
  exact hw (mem_of_walk_avoiding hcross p hu)

/-- The simple-graph view of a connected bridgeless graph is bridgeless in the shared sense. -/
lemma isBridgeless_ofSimpleGraph (G : SimpleGraph V) [DecidableRel G.Adj] (hconn : G.Connected)
    (hb : SimpleGraph.HasNoBridge G) : (Graph.ofSimpleGraph G).IsBridgeless := by
  intro S _ hSne hcompl
  obtain ⟨X, rfl⟩ : ∃ X : Finset V, S = (X : Set V) :=
    ⟨(Set.toFinite S).toFinset, (Set.Finite.coe_toFinset _).symm⟩
  obtain ⟨x, hx⟩ := hSne
  obtain ⟨y, hy⟩ := hcompl
  have hXne : X.Nonempty := ⟨x, Finset.mem_coe.mp hx⟩
  have hXc : (univ \ X).Nonempty :=
    ⟨y, Finset.mem_sdiff.mpr ⟨Finset.mem_univ y, fun h => hy.2 (Finset.mem_coe.mpr h)⟩⟩
  rw [Graph.ncard_edgeBoundary_ofSimpleGraph]
  exact two_le_edgeBoundary_card G hconn hb hXne hXc

/-- Petersen's theorem for connected bridgeless cubic graphs: such a graph has a perfect matching. -/
theorem nonempty_perfectMatching_of_connected (G : SimpleGraph V) [DecidableRel G.Adj]
    (hC : SnarkBounds.IsCubic G) (hb : SimpleGraph.HasNoBridge G) (hconn : G.Connected) :
    Nonempty (Cubic.Matching.PerfectMatchingEdges G) := by
  classical
  have hcub : ∀ v ∈ (Graph.ofSimpleGraph G).vertexSet, (Graph.ofSimpleGraph G).degree v = 3 :=
    (Graph.isCubic_iff_ofSimpleGraph G).mpr (isCubic_shared_of_isCubic G hC)
  have hV : (Graph.ofSimpleGraph G).vertexSet.Finite := Set.finite_univ
  have hE : (Graph.ofSimpleGraph G).edgeSet.Finite := Set.toFinite _
  obtain ⟨M, hM⟩ := Graph.exists_isPerfectMatching_of_isBridgeless hV hE hcub
    (isBridgeless_ofSimpleGraph G hconn hb)
  have hMfin : M.Finite := hE.subset hM.1
  refine ⟨⟨hMfin.toFinset, ?_⟩⟩
  have hM' : (Graph.ofSimpleGraph G).IsPerfectMatching (hMfin.toFinset : Set (Sym2 V)) := by
    rw [Set.Finite.coe_toFinset]
    exact hM
  exact (Graph.isPerfectMatching_ofSimpleGraph_iff G hMfin.toFinset).mpr hM'

end SnarkBounds
