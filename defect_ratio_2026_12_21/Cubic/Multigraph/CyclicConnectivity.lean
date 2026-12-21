module

public import Cubic.Multigraph.Connectivity
public import Cubic.Multigraph.Walk

@[expose] public section

/-! Cycle-sensitive cut bounds use actual edge-identified elementary cycles.
Loops and parallel-edge digons therefore participate in cyclic shores. -/

namespace Graph

variable {α β : Type*} (G : Graph α β)

/-- The shore contains the vertex support of an actual elementary cycle. -/
def HasCycleOn (S : Set α) : Prop :=
  ∃ C : Graph.Walk.Cycle (G := G), C.vertexSupport ⊆ S

/-- Every elementary cycle has at least `k` edges; acyclic graphs satisfy every bound. -/
def GirthAtLeast (k : ℕ) : Prop :=
  ∀ C : Graph.Walk.Cycle (G := G), k ≤ C.walk.length

/-- Every cut with cycles on both sides contains at least `k` distinct edges. Natural cut sizes
are meaningful for finite edge sets; the statement takes no finiteness argument. -/
def CyclicEdgeConnAtLeast (k : ℕ) : Prop :=
  ∀ S : Set α, S ⊆ V(G) → G.HasCycleOn S → G.HasCycleOn (V(G) \ S) →
    k ≤ (G.edgeBoundary S).ncard

variable {G}

theorem HasCycleOn.nonempty {S : Set α} (h : G.HasCycleOn S) : S.Nonempty := by
  obtain ⟨C, hC⟩ := h
  exact ⟨C.base, hC C.base_mem_vertexSupport⟩

theorem HasCycleOn.mono {S T : Set α} (h : G.HasCycleOn S) (hST : S ⊆ T) :
    G.HasCycleOn T := by
  obtain ⟨C, hC⟩ := h
  exact ⟨C, hC.trans hST⟩

theorem EdgeConnAtLeast.cyclic {k : ℕ} (h : G.EdgeConnAtLeast k) :
    G.CyclicEdgeConnAtLeast k := by
  intro S hS hleft hright
  exact h S hS hleft.nonempty hright.nonempty

theorem CyclicEdgeConnAtLeast.mono {k l : ℕ}
    (h : G.CyclicEdgeConnAtLeast k)
    (hl : l ≤ k) : G.CyclicEdgeConnAtLeast l := by
  intro S hS hleft hright
  exact hl.trans (h S hS hleft hright)

theorem GirthAtLeast.mono {k l : ℕ} (h : G.GirthAtLeast k) (hl : l ≤ k) :
    G.GirthAtLeast l := fun C => hl.trans (h C)

/-- A loop rules out girth at least two. -/
theorem not_girthAtLeast_two_of_loop {x : α} {e : β} (he : G.IsLoopAt e x) :
    ¬ G.GirthAtLeast 2 := by
  intro h
  have hbad := h (Graph.loopCycle he)
  change 2 ≤ 1 at hbad
  omega

/-- Parallel non-loop edges rule out girth at least three. -/
theorem not_girthAtLeast_three_of_parallel {x y : α} {e f : β}
    (he : G.IsLink e x y) (hf : G.IsLink f x y) (hef : e ≠ f) (hxy : x ≠ y) :
    ¬ G.GirthAtLeast 3 := by
  intro h
  have hbad := h (Graph.parallelDigonCycle he hf hef hxy)
  change 3 ≤ 2 at hbad
  omega

end Graph
