module

public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.Combinatorics.SimpleGraph.DegreeSum
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.EdgeConnectivity
public import Mathlib.Data.Sym.Sym2
public import Mathlib.Data.Finset.Basic
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Fintype.Basic

@[expose] public section

/-!
# Basic finite simple-graph interfaces

These definitions are deliberately small and use Mathlib's existing
`SimpleGraph`, `Finset`, and `Sym2` representations.  They are intended to be
general graph infrastructure, not definitions tied to a particular paper.
-/

namespace SimpleGraph

open Finset

variable {V : Type*} [Fintype V] [DecidableEq V]

/-! ## Edges, degree, and cubic graphs -/

/-- The finite set of edges incident with a vertex. -/
def incident (G : SimpleGraph V) [DecidableRel G.Adj] (v : V) : Finset (Sym2 V) :=
  G.edgeFinset.filter (fun e => v ∈ e)

/-- An edge is incident with `v` exactly when it is an edge of `G` containing `v`. -/
@[simp] theorem mem_incident (G : SimpleGraph V) [DecidableRel G.Adj] (v : V) (e : Sym2 V) :
    e ∈ incident G v ↔ e ∈ G.edgeFinset ∧ v ∈ e := by
  simp only [incident, Finset.mem_filter]

/-- A simple graph is cubic when every vertex has degree three: Mathlib's `IsRegularOfDegree 3`.
The only instance argument is the `LocallyFinite` requirement of that definition (for finite
vertex types it is found from `DecidableRel G.Adj`). -/
abbrev IsCubic (G : SimpleGraph V) [G.LocallyFinite] : Prop :=
  G.IsRegularOfDegree 3

/-- Every unordered pair has two endpoint witnesses. -/
lemma sym2_exists {α : Type*} (q : Sym2 α) : ∃ u v : α, q = s(u, v) := by
  induction q using Sym2.ind with
  | h u v => exact ⟨u, v, rfl⟩

/-- The incident edge set of `v` has `degree v` elements. -/
lemma incident_card_eq_degree (G : SimpleGraph V) [DecidableRel G.Adj] (v : V) :
    (incident G v).card = G.degree v := by
  classical
  have hinc : incident G v = G.incidenceFinset v := by
    ext e
    induction e using Sym2.ind with
    | h x y =>
      simp only [incident, Finset.mem_filter, SimpleGraph.mem_edgeFinset,
        SimpleGraph.mem_incidenceFinset, SimpleGraph.mk'_mem_incidenceSet_iff,
        SimpleGraph.mem_edgeSet, Sym2.mem_iff]
  rw [hinc, SimpleGraph.card_incidenceFinset_eq_degree]

/-- Cubicity read as the cardinality of the incident edge sets. -/
theorem isCubic_iff_incident_card_eq_three (G : SimpleGraph V) [DecidableRel G.Adj] :
    IsCubic G ↔ ∀ v, (incident G v).card = 3 := by
  simp only [IsCubic, IsRegularOfDegree]
  constructor
  · intro h v
    rw [incident_card_eq_degree]
    exact h v
  · intro h v
    rw [← incident_card_eq_degree]
    exact h v

/-! ## Finite shores and cuts -/

/-- Edges with one endpoint in `X` and one endpoint outside `X`. -/
def edgeBoundary (G : SimpleGraph V) [DecidableRel G.Adj] (X : Finset V) :
    Finset (Sym2 V) :=
  G.edgeFinset.filter (fun e =>
    ∃ u ∈ X, ∃ w ∉ X, e = s(u, w))

/-- Edges whose two endpoints lie in `X`. -/
def internalEdges (G : SimpleGraph V) [DecidableRel G.Adj] (X : Finset V) :
    Finset (Sym2 V) :=
  G.edgeFinset.filter (fun e => ∀ u ∈ e, u ∈ X)

/-- A shore contains a cycle when its induced graph is not acyclic. -/
def cyclicShore (G : SimpleGraph V) (X : Finset V) : Prop :=
  ¬ (G.induce (X : Set V)).IsAcyclic

/-- Both shores of `X` are nonempty and contain a cycle. -/
def IsCyclicCut (G : SimpleGraph V) (X : Finset V) : Prop :=
  X.Nonempty ∧ (univ \ X).Nonempty ∧ cyclicShore G X ∧
    cyclicShore G (univ \ X)

/-- Complementing a cyclic cut swaps its two nonempty cyclic shores. -/
theorem isCyclicCut_compl (G : SimpleGraph V) (X : Finset V)
    (h : IsCyclicCut G X) : IsCyclicCut G (univ \ X) := by
  have hcomplement : univ \ (univ \ X) = X :=
    Finset.sdiff_sdiff_eq_self (Finset.subset_univ X)
  rw [IsCyclicCut] at h ⊢
  rcases h with ⟨hX, hXc, hcycX, hcycXc⟩
  refine ⟨hXc, ?_, hcycXc, ?_⟩
  · rw [hcomplement]
    exact hX
  · rw [hcomplement]
    exact hcycX

/-- Every cyclic cut has at least `k` crossing edges. -/
def CyclicallyAtLeast (G : SimpleGraph V) [DecidableRel G.Adj] (k : Nat) : Prop :=
  ∀ X, IsCyclicCut G X → k ≤ (edgeBoundary G X).card

/-- Cyclic edge-connectivity is exactly `k` when the lower bound is attained. -/
def CyclicallyExactly (G : SimpleGraph V) [DecidableRel G.Adj] (k : Nat) : Prop :=
  CyclicallyAtLeast G k ∧ ∃ X, IsCyclicCut G X ∧ (edgeBoundary G X).card = k

/-- Every edge of `G` is non-bridging. Superseded by `SimpleGraph.IsBridgeless` (edge-set form,
no finiteness); kept only for the `Cubic/Connectivity` consumers until they are switched. -/
def HasNoBridge (G : SimpleGraph V) [DecidableRel G.Adj] : Prop :=
  ∀ e, e ∈ G.edgeFinset → ¬ G.IsBridge e

omit [Fintype V] [DecidableEq V] in
/-- A simple graph is bridgeless when no edge of it is a bridge. The predicate ranges over the
edge set only: Mathlib's `IsBridge` of a non-edge is non-reachability, so an unguarded quantifier
would hide the connectedness conjunct. It needs no finiteness; the connectivity equivalence is
`SimpleGraph.isEdgeConnected_two_iff_preconnected_isBridgeless`. -/
def IsBridgeless (G : SimpleGraph V) : Prop :=
  ∀ e ∈ G.edgeSet, ¬ G.IsBridge e

omit [Fintype V] [DecidableEq V] in
/-- If `G - s(a, b)` joins `a` to `b`, then `G - s(a, b)` joins the ends of every walk of `G`:
each edge `s(a, b)` on the walk is replaced by a walk of `G - s(a, b)` between its ends. -/
theorem reachable_deleteEdges_singleton_of_walk (G : SimpleGraph V) {a b : V}
    (hr : (G.deleteEdges {s(a, b)}).Reachable a b) {x y : V} (p : G.Walk x y) :
    (G.deleteEdges {s(a, b)}).Reachable x y := by
  induction p with
  | nil => exact SimpleGraph.Reachable.refl _
  | @cons u w z h p ih =>
    by_cases hs : s(u, w) = s(a, b)
    · rcases Sym2.eq_iff.mp hs with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact hr.trans ih
      · exact hr.symm.trans ih
    · have hadj : (G.deleteEdges {s(a, b)}).Adj u w :=
        deleteEdges_adj.2 ⟨h, fun hm => hs (Set.mem_singleton_iff.mp hm)⟩
      exact hadj.reachable.trans ih

omit [Fintype V] [DecidableEq V] in
/-- For a simple graph, 2-edge-connectivity is connectivity together with bridgelessness. No
finiteness is needed: `Preconnected` covers the empty and one-vertex graphs. -/
theorem isEdgeConnected_two_iff_preconnected_isBridgeless (G : SimpleGraph V) :
    G.IsEdgeConnected 2 ↔ G.Preconnected ∧ G.IsBridgeless := by
  constructor
  · intro h
    refine ⟨h.preconnected two_ne_zero, fun e _ hb => ?_⟩
    obtain ⟨a, b, rfl⟩ := Sym2.exists.mp ⟨e, rfl⟩
    rw [isBridge_iff] at hb
    exact hb (isEdgeConnected_two.mp h _ a b)
  · rintro ⟨hP, hB⟩
    rw [isEdgeConnected_two]
    intro e
    obtain ⟨a, b, rfl⟩ := Sym2.exists.mp ⟨e, rfl⟩
    intro x y
    obtain ⟨p⟩ := hP x y
    by_cases hmem : s(a, b) ∈ p.edges
    · have hr : (G.deleteEdges {s(a, b)}).Reachable a b := by
        have hnb := hB _ (p.edges_subset_edgeSet hmem)
        rw [isBridge_iff, not_not] at hnb
        exact hnb
      exact reachable_deleteEdges_singleton_of_walk G hr p
    · exact reachable_deleteEdges_iff_exists_walk.2 ⟨p, hmem⟩

/-- Every nontrivial shore has at least `k` crossing edges. -/
def EdgeBoundaryAtLeast (G : SimpleGraph V) [DecidableRel G.Adj] (k : Nat) : Prop :=
  ∀ X, X.Nonempty → (univ \ X).Nonempty → k ≤ (edgeBoundary G X).card

/-- The edge boundary is invariant under taking the complementary shore. -/
lemma edgeBoundary_compl (G : SimpleGraph V) [DecidableRel G.Adj] (X : Finset V) :
    edgeBoundary G (univ \ X) = edgeBoundary G X := by
  classical
  ext e
  simp only [edgeBoundary, mem_filter, mem_sdiff, mem_univ, true_and]
  constructor
  · rintro ⟨he, u, hu_not, w, hw_not_not, rfl⟩
    have hw : w ∈ X := by
      by_contra h
      exact hw_not_not (by simpa using h)
    exact ⟨he, w, hw, u, hu_not, by rw [Sym2.eq_swap]⟩
  · rintro ⟨he, u, hu, w, hw, rfl⟩
    have hu_not_not : ¬(u ∉ X) := fun h => h hu
    exact ⟨he, w, hw, u, hu_not_not, by rw [Sym2.eq_swap]⟩

end SimpleGraph
