module
public import Cubic.CyclicParts.ThreadLiftCycle
public import Cubic.CyclicParts.ThreadVerts

@[expose] public section

/-!
# Vertex-disjoint thread cycles have vertex-disjoint lifts

Leaf module for task A4. Two vertex-disjoint cycles of `threadGraph G P` lift to
G-walks with no common vertex. A common vertex is either a branch vertex, which lies
in both cycle vertex sets, or an interior vertex of a thread from each cycle; in the
latter case the two threads coincide by `thrVerts_eq`, and the shared thread has one
end on both cycles by uniqueness of link ends.
-/

namespace SimpleGraph

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- Interior vertices of a thread class are not branch vertices. -/
theorem notMem_branchSet_of_mem_thrVerts {P : Finset V} {t : Thread G P} {x : V}
    (hx : x ∈ thrVerts G t) : x ∉ branchSet G P := by
  obtain ⟨a, rfl⟩ := exists_threadMk G t
  rw [thrVerts_threadMk] at hx
  exact (Finset.mem_sdiff.1 hx).2

/-- Vertex-disjoint `threadGraph` cycles have lifts with no common vertex. -/
theorem lift_disjoint {P : Finset V}
    (hP : ∀ v ∈ P, 2 ≤ innerDeg G P v ∧ innerDeg G P v ≤ 3)
    {C D : Graph.Walk.Cycle (G := threadGraph G P)}
    (hCD : ∀ x, x ∈ C.vertexSupport → x ∈ D.vertexSupport → False)
    {qC : G.Walk C.base C.base} {qD : G.Walk D.base D.base}
    (hqC : ∀ w ∈ qC.support, w ∈ branchSet G P ∨ ∃ t ∈ C.walk.edges, w ∈ thrVerts G t)
    (hqD : ∀ w ∈ qD.support, w ∈ branchSet G P ∨ ∃ t ∈ D.walk.edges, w ∈ thrVerts G t)
    (hCb : ∀ w ∈ qC.support, w ∈ branchSet G P → w ∈ C.vertexSupport)
    (hDb : ∀ w ∈ qD.support, w ∈ branchSet G P → w ∈ D.vertexSupport) :
    ∀ w, w ∈ qC.support → w ∈ qD.support → False := by
  have ends : ∀ {x z : V} (p : Graph.Walk (G := threadGraph G P) x z) {t : Thread G P},
      t ∈ p.edges → ∃ a b, (threadGraph G P).IsLink t a b ∧ a ∈ p.vertices ∧ b ∈ p.vertices := by
    intro x z p
    induction p with
    | nil =>
      intro t ht
      simp only [Graph.Walk.edges_nil, List.not_mem_nil] at ht
    | cons e h p ih =>
      intro t ht
      simp only [Graph.Walk.edges_cons, List.mem_cons] at ht
      rcases ht with rfl | ht
      · exact ⟨_, _, h, Graph.Walk.start_mem_vertices _,
          List.mem_cons_of_mem _ (Graph.Walk.start_mem_vertices _)⟩
      · obtain ⟨a, b, hab, ha, hb⟩ := ih ht
        exact ⟨a, b, hab, List.mem_cons_of_mem _ ha, List.mem_cons_of_mem _ hb⟩
  intro w hwC hwD
  rcases hqC w hwC with hwB | ⟨t, htC, hwt⟩
  · rcases hqD w hwD with hwB' | ⟨t', htD, hwt'⟩
    · exact hCD w (hCb w hwC hwB) (hDb w hwD hwB')
    · exact absurd hwB (notMem_branchSet_of_mem_thrVerts G hwt')
  · have hwB : w ∉ branchSet G P := notMem_branchSet_of_mem_thrVerts G hwt
    rcases hqD w hwD with hwB' | ⟨t', htD, hwt'⟩
    · exact hwB hwB'
    · have htt : t = t' := thrVerts_eq G hP hwt hwt'
      subst htt
      obtain ⟨a, _b, hab, haC, _hbC⟩ := ends C.walk htC
      obtain ⟨a', b', ha'b', haD, hbD⟩ := ends D.walk htD
      rcases (threadGraph G P).eq_or_eq_of_isLink_of_isLink hab ha'b' with rfl | rfl
      · exact hCD _ haC haD
      · exact hCD _ haC hbD

/-- Every two cycles of `threadGraph G P` meet, if every two G-cycles supported
in `P` meet. The hypothesis `hmeetG` is supplied in the assembly by
`exists_common_vertex_of_cycles` whenever `P.card < 2 * g`.

Interface note: this uses `lift_isCycle` with one conjunct beyond the A3.3
handoff statement, namely that every lift vertex is a branch vertex or lies in
`thrVerts` of a cycle edge. The `lift_isCycle` witness is built from
`exists_lift_walk_branch`, which provides that conjunct, and `lift_disjoint`
needs it. If A3.3 implements exactly the handoff statement, add the conjunct
there. -/
theorem threadGraph_cycles_meet {P : Finset V}
    (hP : ∀ v ∈ P, 2 ≤ innerDeg G P v ∧ innerDeg G P v ≤ 3)
    (hmeetG : ∀ {u v : V} (c : G.Walk u u) (d : G.Walk v v),
      c.IsCycle → d.IsCycle → (∀ y ∈ c.support, y ∈ P) → (∀ y ∈ d.support, y ∈ P) →
      ∃ y, y ∈ c.support ∧ y ∈ d.support) :
    ∀ C D : Graph.Walk.Cycle (G := threadGraph G P),
      ∃ x, x ∈ C.vertexSupport ∧ x ∈ D.vertexSupport := by
  intro C D
  by_contra hcon
  have hCD : ∀ x, x ∈ C.vertexSupport → x ∈ D.vertexSupport → False := by
    intro x hxC hxD
    exact hcon ⟨x, hxC, hxD⟩
  obtain ⟨qC, hqCyc, hqCP, hqCsupp, _hqClen, hqCb⟩ := lift_isCycle G hP C
  obtain ⟨qD, hqDyc, hqDP, hqDsupp, _hqDlen, hqDb⟩ := lift_isCycle G hP D
  obtain ⟨y, hyC, hyD⟩ := hmeetG qC qD hqCyc hqDyc hqCP hqDP
  exact lift_disjoint G hP hCD hqCsupp hqDsupp hqCb hqDb y hyC hyD

end SimpleGraph
