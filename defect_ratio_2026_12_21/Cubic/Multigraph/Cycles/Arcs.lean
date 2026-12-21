module

public import Mathlib.Algebra.Group.Nat.Even
public import Cubic.Multigraph.Walk
public import Cubic.Multigraph.CycleIncidence

@[expose] public section

/-!
# Arc triples of walks and bipartite parity of cycles

The arc triples `(edge, departure, arrival)` of an edge-identified walk, with their projections,
and the parity of walks and elementary cycles in a bipartite multigraph: an elementary cycle of a
bipartite multigraph has even length.
-/

namespace Graph

open scoped Classical

universe u v

variable {α : Type u} {β : Type v} {G : Graph α β}

namespace Walk

/-- The arc triples of a walk: each traversed edge with its departure and arrival vertex. -/
def arcs : {x y : α} → G.Walk x y → List (β × α × α)
  | _, _, .nil _ => []
  | x, _, .cons e _ p => (e, x, p.start) :: p.arcs

/-- The number of arc triples of a walk is its length. -/
theorem arcs_length {x y : α} (p : G.Walk x y) : p.arcs.length = p.length := by
  induction p with
  | nil => rfl
  | cons e h q ih => simp [arcs, Graph.Walk.length, ih]

/-- The edge projections of the arc triples of a walk are its edges, in order. -/
theorem map_fst_arcs {x y : α} (p : G.Walk x y) : p.arcs.map Prod.fst = p.edges := by
  induction p with
  | nil => rfl
  | cons e h q ih => simp [arcs, Graph.Walk.edges, ih]

/-- The vertex list of a walk is its start followed by the tail of its vertex list. -/
theorem vertices_eq_cons_tail {x y : α} (q : G.Walk x y) :
    q.vertices = x :: q.vertices.tail := by
  cases q <;> rfl

/-- The arrival vertices of the arc triples of a walk are its vertices other than the start. -/
theorem map_thd_arcs {x y : α} (p : G.Walk x y) :
    p.arcs.map (fun t => t.2.2) = p.vertices.tail := by
  induction p with
  | nil => rfl
  | @cons a b c e h q ih =>
    simp only [arcs, List.map_cons, ih]
    show q.start :: q.vertices.tail = q.vertices
    rw [vertices_eq_cons_tail q]
    rfl

/-- The departure vertices of the arc triples of a walk are its departure list. -/
theorem map_snd_arcs {x y : α} (p : G.Walk x y) :
    p.arcs.map (fun t => t.2.1) = p.tails := by
  induction p with
  | nil => rfl
  | cons e h q ih => simp [arcs, Graph.Walk.tails, ih]

/-- Each arc triple of a walk is a link of its edge between its departure and arrival vertices. -/
theorem mem_arcs_isLink {x y : α} (p : G.Walk x y) {t : β × α × α} (ht : t ∈ p.arcs) :
    G.IsLink t.1 t.2.1 t.2.2 := by
  induction p with
  | nil => simp [arcs] at ht
  | @cons a b c e h q ih =>
    simp only [arcs, List.mem_cons] at ht
    rcases ht with rfl | ht
    · exact h
    · exact ih ht

/-- In a closed walk, the arrival list and the departure list have the same multiplicities. -/
theorem countP_tail_closed {b : α} (p : G.Walk b b) (x : α) :
    p.vertices.tail.countP (fun u => decide (x = u)) = p.tails.countP (fun u => decide (x = u)) := by
  have h1 : p.vertices = p.tails ++ [b] := Graph.vertices_eq_tails_append p
  have h2 := vertices_eq_cons_tail p
  have e1 : p.vertices.countP (fun u => decide (x = u)) =
      p.tails.countP (fun u => decide (x = u)) + (if x = b then 1 else 0) := by
    rw [h1, List.countP_append]
    simp
  have e2 : p.vertices.countP (fun u => decide (x = u)) =
      (if x = b then 1 else 0) + p.vertices.tail.countP (fun u => decide (x = u)) := by
    conv_lhs => rw [h2]
    simp only [List.countP_cons, decide_eq_true_eq]
    omega
  omega

end Walk

/-- Parity in a bipartite graph: the two ends of a walk have equal colors exactly when the
walk has even length. -/
theorem color_eq_iff_even_length {col : α → Bool}
    (hcol : ∀ e x y, G.IsLink e x y → col x ≠ col y) :
    ∀ {x y : α} (p : G.Walk x y), (col x = col y ↔ Even p.length) := by
  intro x y p
  induction p with
  | nil => simp
  | @cons a b c e h q ih =>
    have hab := hcol e a b h
    rw [Graph.Walk.length_cons, Nat.even_add_one, ← ih]
    generalize col a = s at *
    generalize col b = t at *
    generalize col c = w at *
    cases s <;> cases t <;> cases w <;> simp_all

/-- An elementary cycle of a bipartite multigraph has even length. -/
theorem Cycle.even_length_of_bipartite {col : α → Bool}
    (hcol : ∀ e x y, G.IsLink e x y → col x ≠ col y) (C : Walk.Cycle (G := G)) :
    Even C.walk.length :=
  (color_eq_iff_even_length hcol C.walk).mp rfl

end Graph
