module

public import Cubic.GraphData
public import Mathlib.Combinatorics.SimpleGraph.Metric

@[expose] public section

/-!
# Certificates for distances in finite graphs

An external search may supply a path and integer labels on vertices. A path
of length `d` proves distance at most `d`. If labels rise by at most one
along every graph edge and rise by exactly `d` between the endpoints, every
walk between them has length at least `d`. The checking statements below use
the actual graph adjacency, so callers must first establish the exact graph
represented by any imported table.
-/

namespace SimpleGraph

variable {V : Type*} {G : SimpleGraph V}

/-- A vertex potential that can rise by at most one along each directed edge. -/
def IsDistancePotential (G : SimpleGraph V) (p : V → ℕ) : Prop :=
  ∀ ⦃u v⦄, G.Adj u v → p v ≤ p u + 1

/-- Every walk bounds the increase of a valid potential by its length. -/
theorem Walk.potential_le {p : V → ℕ} (hp : IsDistancePotential G p)
    {u v : V} (w : G.Walk u v) : p v ≤ p u + w.length := by
  induction w with
  | nil => simp
  | cons h w ih =>
      have hstep := hp h
      simp only [Walk.length_cons]
      omega

/-- A path of length `d` and a tight potential certify exact distance `d`. -/
theorem dist_eq_of_walk_potential {p : V → ℕ} (hp : IsDistancePotential G p)
    {u v : V} (w : G.Walk u v)
    (htight : p v = p u + w.length) : G.dist u v = w.length := by
  have hupper := SimpleGraph.dist_le w
  obtain ⟨shortest, hshortest⟩ := w.reachable.exists_walk_length_eq_dist
  have hlower := shortest.potential_le hp
  omega

/-- The same certificate gives the extended distance, including the proof
that the endpoints are reachable. -/
theorem edist_eq_of_walk_potential {p : V → ℕ} (hp : IsDistancePotential G p)
    {u v : V} (w : G.Walk u v)
    (htight : p v = p u + w.length) : G.edist u v = w.length := by
  have hdist := dist_eq_of_walk_potential hp w htight
  have hcoe := w.reachable.coe_dist_eq_edist
  rw [← hcoe, hdist]

/-- A list of vertices is a convenient external path certificate. Its
adjacency and endpoint obligations can be discharged by `decide` on a
concrete finite edge table. -/
theorem dist_eq_of_list_potential {p : V → ℕ} (hp : IsDistancePotential G p)
    {u v : V} (path : List V) (hne : path ≠ [])
    (hstart : path.head hne = u) (hend : path.getLast hne = v)
    (hchain : path.IsChain G.Adj)
    (htight : p v = p u + (path.length - 1)) :
    G.dist u v = path.length - 1 := by
  subst u
  subst v
  have hw := dist_eq_of_walk_potential hp (Walk.ofSupport path hne hchain)
    (by simpa only [Walk.length_ofSupport] using htight)
  simpa only [Walk.length_ofSupport] using hw

/-- A checked vertex list witnesses reachability. This is also the positive
half of a boundary-path profile for a selected multipole edge set. -/
theorem reachable_of_list {u v : V} (path : List V) (hne : path ≠ [])
    (hstart : path.head hne = u) (hend : path.getLast hne = v)
    (hchain : path.IsChain G.Adj) : G.Reachable u v := by
  subst u
  subst v
  exact (Walk.ofSupport path hne hchain).reachable

/-- A closed vertex shore separates its members from vertices outside it.
For finite data, checking all graph edges against the shore certifies the
absence of a boundary path without exploring every possible path. -/
theorem not_reachable_of_closed {u v : V} (S : Set V)
    (hu : u ∈ S) (hv : v ∉ S)
    (hclosed : ∀ ⦃x y⦄, x ∈ S → G.Adj x y → y ∈ S) :
    ¬ G.Reachable u v := by
  rintro ⟨w⟩
  have hend : ∀ {x y : V} (p : G.Walk x y), x ∈ S → y ∈ S := by
    intro x y p
    induction p with
    | nil => exact id
    | cons h p ih =>
        intro hx
        exact ih (hclosed hx h)
  exact hv (hend w hu)

/-- If a vertex predicate is preserved across every edge, it has the same
truth value at the two ends of every walk. -/
theorem Walk.iff_of_steps {P : V → Prop} {u v : V}
    (hstep : ∀ ⦃x y⦄, G.Adj x y → (P x ↔ P y))
    (w : G.Walk u v) : P u ↔ P v := by
  induction w with
  | nil => rfl
  | cons hadj w ih => exact (hstep hadj).trans ih

/-- A vertex predicate stays constant along a walk in an edge-deleted graph
when every retained edge preserves it. -/
theorem Walk.iff_of_deleteEdges_steps {B : Set (Sym2 V)} {P : V → Prop}
    {u v : V}
    (hstep : ∀ ⦃x y⦄, G.Adj x y → s(x, y) ∉ B → (P x ↔ P y))
    (w : (G.deleteEdges B).Walk u v) : P u ↔ P v := by
  have hstep' : ∀ ⦃x y⦄, (G.deleteEdges B).Adj x y → (P x ↔ P y) := by
    intro x y hadj
    rw [deleteEdges_adj] at hadj
    exact hstep hadj.1 hadj.2
  exact Walk.iff_of_steps hstep' w

end SimpleGraph

namespace Cubic.GraphData.EdgeTable

variable {V : Type*} [DecidableEq V]

/-- Check both orientations of an unordered edge with one symmetric Boolean. -/
def potentialEdgeCheck (p : V → ℕ) : Sym2 V → Bool :=
  Sym2.lift ⟨fun u v => decide (p v ≤ p u + 1 ∧ p u ≤ p v + 1), by
    intro u v
    simp only [and_comm]⟩

/-- Check only the edges in the table, rather than all vertex pairs. -/
def checkPotential (T : EdgeTable V) (p : V → ℕ) : Bool :=
  decide (∀ e ∈ T.edges, potentialEdgeCheck p e = true)

/-- A successful edge scan gives the graph-wide lower-bound invariant. -/
theorem isDistancePotential_of_check (T : EdgeTable V) (p : V → ℕ)
    (hcheck : T.checkPotential p = true) :
    T.graph.IsDistancePotential p := by
  intro u v huv
  have hmem : s(u, v) ∈ T.edges := (T.adj_iff u v).mp huv
  have hall : ∀ e ∈ T.edges, potentialEdgeCheck p e = true := by
    exact of_decide_eq_true (show decide (∀ e ∈ T.edges, potentialEdgeCheck p e = true) = true
      from hcheck)
  have hok := hall (s(u, v)) hmem
  have hboth : p v ≤ p u + 1 ∧ p u ≤ p v + 1 := by
    simpa only [potentialEdgeCheck, Sym2.lift_mk, decide_eq_true_eq] using hok
  exact hboth.1

end Cubic.GraphData.EdgeTable
