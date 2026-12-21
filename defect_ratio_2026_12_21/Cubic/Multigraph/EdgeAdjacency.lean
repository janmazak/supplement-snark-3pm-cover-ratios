module

public import Cubic.Multigraph.Multipole

@[expose] public section

/-!
# Edge adjacency and edge chains of a multigraph (SR-3)

Two distinct edges are adjacent when they share an end vertex (the line-graph relation). Parallel
edges are adjacent, and a loop is adjacent to every other edge at its vertex. Edge chains are
sequences of edges with consecutive adjacency; they are used by the potential and drift arguments
(`Underlying/Adjacency`, `Drift`).
-/

namespace Graph

variable {α β : Type*} (G : Graph α β)

/-- Distinct edges `e, f` are adjacent when some vertex is incident with both. -/
def EdgeAdjacent (e f : β) : Prop :=
  e ≠ f ∧ ∃ x : α, G.Inc e x ∧ G.Inc f x

theorem EdgeAdjacent.ne {e f : β} (h : G.EdgeAdjacent e f) : e ≠ f := h.1

theorem EdgeAdjacent.symm {e f : β} (h : G.EdgeAdjacent e f) : G.EdgeAdjacent f e := by
  obtain ⟨x, hx, hf⟩ := h.2
  exact ⟨h.1.symm, x, hf, hx⟩

theorem EdgeAdjacent.not_refl (e : β) : ¬ G.EdgeAdjacent e e := fun h => h.1 rfl

theorem EdgeAdjacent.edge_mem_left {e f : β} (h : G.EdgeAdjacent e f) : e ∈ E(G) := by
  obtain ⟨x, hx, _⟩ := h.2
  exact hx.edge_mem

theorem EdgeAdjacent.edge_mem_right {e f : β} (h : G.EdgeAdjacent e f) : f ∈ E(G) :=
  EdgeAdjacent.edge_mem_left G (EdgeAdjacent.symm G h)

/-- An edge chain of length `n` in `G`: consecutive entries `p i`, `p (i+1)` for `i < n` are
adjacent edges. -/
def IsEdgeChain (p : ℕ → β) (n : ℕ) : Prop :=
  ∀ i < n, G.EdgeAdjacent (p i) (p (i + 1))

/-- The first edge of a nonempty chain lies in the edge set. -/
theorem IsEdgeChain.left_mem {p : ℕ → β} {n : ℕ} (h : G.IsEdgeChain p n) (hn : 0 < n) :
    p 0 ∈ E(G) :=
  EdgeAdjacent.edge_mem_left G (h 0 hn)

/-- Reversing an edge chain gives an edge chain for the reversed labelling `i ↦ p (n - i)`. -/
theorem IsEdgeChain.reverse {p : ℕ → β} {n : ℕ} (h : G.IsEdgeChain p n) :
    G.IsEdgeChain (fun i => p (n - i)) n := by
  intro i hi
  have h' := (EdgeAdjacent.symm G (h (n - (i + 1)) (by omega)))
  have e : n - (i + 1) + 1 = n - i := by omega
  rw [e] at h'
  exact h'

end Graph
