module
public import Cubic.CyclicParts.ThreadInnerCount
public import Cubic.Multigraph.Walk

@[expose] public section

/-!
# Lifting walks of the thread multigraph to `G`

Leaf module for task S1b (lifting), see `ThreadGraph`, `ThreadMultigraph`, `ThreadInnerCount`.
Setting: `G` finite simple, `P` finite with every vertex of `P` of degree `2` or `3` in `G[P]`,
branch set `B = branchSet G P`, multigraph `threadGraph G P` on `B`.

* `exists_walk_of_isLink`: a thread class with ends `x`, `y` is realised by a thread walk of `G`
  from `x` to `y`, with `thrInner t + 1` edges.
* `exists_lift_walk`: every walk `p` of `threadGraph G P` between branch vertices lifts to a walk
  `q` of `G` between the same vertices, inside `P`, with
  `q.length = Σ_{t ∈ p.edges} (thrInner t + 1)`, and every vertex of `q` is a branch vertex or an
  interior vertex of a thread used by `p`.

The closed-walk (cycle) version and the disjointness statements for vertex-disjoint cycles of
`threadGraph` are not in this module yet.
-/

namespace SimpleGraph

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

theorem threadMk_revT {P : Finset V} (a : ThreadWalk G P) :
    threadMk G (revT G a) = threadMk G a :=
  Quotient.sound (Or.inr (revT_revT G a).symm)

/-- A thread class with ends `x` and `y` is realised by a thread walk of `G` from `x` to `y`. -/
theorem exists_walk_of_isLink {P : Finset V} {t : Thread G P} {x y : V}
    (h : (threadGraph G P).IsLink t x y) :
    ∃ (q : G.Walk x y) (hq : IsThread G P q), threadMk G ⟨x, y, ⟨q, hq⟩⟩ = t := by
  obtain ⟨⟨u, v, r, hr⟩, ha, h'⟩ := h
  rcases h' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact ⟨r, hr, ha⟩
  · refine ⟨r.reverse, hr.reverse, ?_⟩
    rw [← ha]
    exact threadMk_revT G ⟨u, v, r, hr⟩

/-- A walk of `threadGraph G P` between branch vertices lifts to a walk of `G` of the summed
length, inside `P`, whose vertices are branch vertices or interior vertices of its threads. -/
theorem exists_lift_walk {P : Finset V} :
    ∀ {x z : V} (p : Graph.Walk (G := threadGraph G P) x z), x ∈ branchSet G P →
      ∃ q : G.Walk x z,
        q.length = (p.edges.map fun t => thrInner G t + 1).sum ∧
        (∀ w ∈ q.support, w ∈ P) ∧
        (∀ w ∈ q.support, w ∈ branchSet G P ∨ ∃ t ∈ p.edges, w ∈ thrVerts G t) ∧
        (∀ w ∈ p.vertices, w ∈ q.support) := by
  intro x z p
  induction p with
  | nil w =>
    intro hx
    refine ⟨SimpleGraph.Walk.nil, by simp, ?_, ?_, ?_⟩
    · intro w hw
      rw [SimpleGraph.Walk.support_nil, List.mem_singleton] at hw
      subst hw
      exact (Finset.mem_filter.1 hx).1
    · intro w hw
      rw [SimpleGraph.Walk.support_nil, List.mem_singleton] at hw
      subst hw
      exact Or.inl hx
    · intro w hw
      simp only [Graph.Walk.vertices, List.mem_singleton] at hw
      subst hw
      exact SimpleGraph.Walk.start_mem_support _
  | @cons x y z t h p ih =>
    intro hx
    have hy : y ∈ branchSet G P := Finset.mem_coe.1 h.right_mem
    obtain ⟨r, hr, hrt⟩ := exists_walk_of_isLink G h
    obtain ⟨q, hql, hqP, hqv, hqs⟩ := ih hy
    have hlen : r.length = thrInner G t + 1 := by
      have h1 : thrInner G t = r.length - 1 := by
        rw [← hrt]
        exact thrInner_threadMk G _
      have := hr.pos
      omega
    refine ⟨r.append q, ?_, ?_, ?_, ?_⟩
    · rw [SimpleGraph.Walk.length_append, hql, hlen, Graph.Walk.edges_cons]
      simp only [List.map_cons, List.sum_cons]
    · intro w hw
      rcases (SimpleGraph.Walk.mem_support_append_iff _ _).1 hw with hw | hw
      · exact hr.inP w hw
      · exact hqP w hw
    · intro w hw
      rcases (SimpleGraph.Walk.mem_support_append_iff _ _).1 hw with hw | hw
      · by_cases hwB : w ∈ branchSet G P
        · exact Or.inl hwB
        · refine Or.inr ⟨t, by simp [Graph.Walk.edges_cons], ?_⟩
          rw [← hrt, thrVerts_threadMk]
          exact Finset.mem_sdiff.2 ⟨List.mem_toFinset.2 hw, hwB⟩
      · rcases hqv w hw with hwB | ⟨t', ht', hw'⟩
        · exact Or.inl hwB
        · exact Or.inr ⟨t', by simp [Graph.Walk.edges_cons, ht'], hw'⟩
    · intro w hw
      simp only [Graph.Walk.vertices, List.mem_cons] at hw
      rcases hw with rfl | hw
      · exact (SimpleGraph.Walk.mem_support_append_iff _ _).2 (Or.inl (SimpleGraph.Walk.start_mem_support _))
      · exact (SimpleGraph.Walk.mem_support_append_iff _ _).2 (Or.inr (hqs w hw))

end SimpleGraph
