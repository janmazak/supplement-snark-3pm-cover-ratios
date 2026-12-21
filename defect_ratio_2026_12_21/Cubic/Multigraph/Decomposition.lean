module

public import Cubic.Multigraph.Walk
public import Mathlib.Algebra.Group.Nat.Even

@[expose] public section

/-!
# Even cycle decompositions of multigraph edges

An even cycle decomposition is an actual finite family of elementary,
edge-identified cycles whose edge lists partition the graph's edge set.
Parallel edges remain distinct throughout.
-/

namespace Graph
variable {α β : Type*}
namespace Walk

variable {α β : Type*} {G : Graph α β}

/-- Every edge identity traversed by a walk belongs to the graph's edge set. -/
theorem edge_mem_of_mem_edges {x y : α} (p : G.Walk x y) {e : β}
    (he : e ∈ p.edges) : e ∈ E(G) := by
  induction p with
  | nil => simp [Walk.edges] at he
  | cons f h p ih =>
    simp only [Walk.edges, List.mem_cons] at he
    rcases he with rfl | he
    · exact h.edge_mem
    · exact ih he

/-- If an edge of a walk is a loop, a nodup departure list forces that loop
to be the last step. -/
theorem loop_edge_of_tails_nodup {x y : α} (p : G.Walk x y)
    {e : β} {z : α} (hloop : G.IsLink e z z) (he : e ∈ p.edges)
    (hnodup : p.tails.Nodup) : z = y ∧ z ∈ p.tails := by
  induction p with
  | nil => simp [Walk.edges] at he
  | @cons a b c f h p ih =>
    simp only [Walk.edges, List.mem_cons] at he
    rcases he with hhead | htail
    · subst e
      have h₁ : a = z := by
        rcases h.left_eq_or_eq hloop with h₁ | h₁ <;> exact h₁
      have h₂ : b = z := by
        rcases h.symm.left_eq_or_eq hloop with h₂ | h₂ <;> exact h₂
      cases p with
      | nil =>
        subst b
        exact ⟨rfl, by simp [Walk.tails, h₁]⟩
      | cons g hg q =>
        have hnot : a ∉ (Walk.cons g hg q).tails := (List.nodup_cons.mp hnodup).1
        have hstart : b ∈ (Walk.cons g hg q).tails := by simp [Walk.tails]
        subst a
        subst b
        exact (hnot hstart).elim
    · have hpNodup : p.tails.Nodup := (List.nodup_cons.mp hnodup).2
      obtain ⟨hfinish, hmem⟩ := ih htail hpNodup
      exact ⟨hfinish, by simp [Walk.tails, hmem]⟩

/-- A loop edge in an elementary cycle forces that cycle to be a singleton
loop. This is why an even cycle decomposition cannot cover loops. -/
theorem Cycle.loop_edge_length_eq_one (C : Walk.Cycle (G := G))
    {e : β} {x : α} (hloop : G.IsLink e x x) (he : e ∈ C.walk.edges) :
    C.walk.length = 1 := by
  rcases C with ⟨⟨base, walk, hpos, htrail⟩, hsimple⟩
  cases walk with
  | nil => simp [Walk.length] at hpos
  | @cons _ y _ f h p =>
    have hnot : base ∉ p.tails := (List.nodup_cons.mp hsimple).1
    simp only [Walk.edges, List.mem_cons] at he
    rcases he with heHead | heTail
    · subst f
      have hbase : base = x := by
        rcases h.left_eq_or_eq hloop with hbase | hbase <;> exact hbase
      have hy : y = x := by
        rcases h.symm.left_eq_or_eq hloop with hy | hy <;> exact hy
      subst y
      cases p with
      | nil => simp [Walk.length]
      | @cons _ _ _ g hg q =>
        have hstart : x ∈ (Walk.cons g hg q).tails := by simp [Walk.tails]
        exact (hnot (hbase.symm ▸ hstart)).elim
    · have hnodup : p.tails.Nodup := (List.nodup_cons.mp hsimple).2
      obtain ⟨hloopFinish, hloopMem⟩ :=
        Walk.loop_edge_of_tails_nodup p hloop heTail hnodup
      exact (hnot (hloopFinish ▸ hloopMem)).elim

end Walk

/-- A finite decomposition of the actual edge set into even elementary cycles.
`covers` records edge coverage; `unique` records that distinct indexed cycles
never share an edge. Each cycle's own trail field rules out repeated edge
identities within that cycle. -/
structure EvenCycleDecomposition (G : Graph α β) where
  count : ℕ
  cycles : Fin count → Walk.Cycle (G := G)
  even : ∀ i, Even (cycles i).walk.length
  covers : ∀ e, e ∈ E(G) ↔ ∃ i, e ∈ (cycles i).walk.edges
  unique : ∀ {e i j}, e ∈ (cycles i).walk.edges → e ∈ (cycles j).walk.edges → i = j

namespace EvenCycleDecomposition

variable {G : Graph α β} (D : EvenCycleDecomposition G)

/-- Edge occurrence in one member of a decomposition. -/
def Occurs (i : Fin D.count) (e : β) : Prop := e ∈ (D.cycles i).walk.edges

theorem edge_list_nodup (i : Fin D.count) : (D.cycles i).walk.edges.Nodup :=
  (D.cycles i).trail

theorem edge_mem_iff (e : β) : e ∈ E(G) ↔ ∃ i, D.Occurs i e := D.covers e

theorem existsUnique_cycle {e : β} (he : e ∈ E(G)) : ∃! i, D.Occurs i e := by
  obtain ⟨i, hi⟩ := (EvenCycleDecomposition.covers D e).mp he
  refine ⟨i, hi, ?_⟩
  intro j hj
  change e ∈ (D.cycles j).walk.edges at hj
  exact (D.unique hi hj).symm

theorem edge_not_in_two_distinct_cycles {e : β} {i j : Fin D.count}
    (hij : i ≠ j) : ¬ D.Occurs i e ∨ ¬ D.Occurs j e := by
  by_contra h
  push Not at h
  exact hij (D.unique h.1 h.2)

/-- An even cycle decomposition excludes every loop edge. -/
theorem loopless (D : EvenCycleDecomposition G) {e : β} {x : α}
    (hloop : G.IsLink e x x) : False := by
  have he : e ∈ E(G) := hloop.edge_mem
  obtain ⟨i, hi⟩ := (EvenCycleDecomposition.covers D e).mp he
  have hlen : (D.cycles i).walk.length = 1 :=
    Graph.Walk.Cycle.loop_edge_length_eq_one (D.cycles i) hloop hi
  have heven : Even 1 := by simpa [hlen] using D.even i
  rcases heven with ⟨k, hk⟩
  omega

end EvenCycleDecomposition

end Graph
