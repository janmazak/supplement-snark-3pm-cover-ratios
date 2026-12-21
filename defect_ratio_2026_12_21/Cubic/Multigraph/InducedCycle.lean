module

public import Cubic.Multigraph.CyclicConnectivity
public import Cubic.Multigraph.CycleIncidence
public import Mathlib.Combinatorics.SimpleGraph.Acyclic

@[expose] public section

/-!
# Cycles from induced simple subgraphs

A simple cycle of the simple graph induced on a vertex set `S` lifts to an elementary
edge-identified cycle of the multigraph `G` with vertex support in `S`. The lift chooses one edge
identity for each simple adjacency (`Graph.Walk.ofSimpleGraphWalk`). Distinct simple steps of a
cycle have distinct end pairs, hence distinct chosen edges, and the departure vertices are those
of the simple cycle.

Batch 2 item B2 (closes the CCI sorry `Structure/Cut.lean` `hasCycleOn_of_induce_isCycle`).
The converse direction is not claimed: a loop or a parallel digon in `G` gives no simple cycle.
-/

namespace Graph

variable {α β : Type*} {G : Graph α β}

/-- Two lists: a list whose cons-form equals an appended singleton has nodup prefix when its tail is nodup. -/
private theorem nodup_of_cons_eq_append_singleton {a : α} {l m : List α}
    (h : a :: l = m ++ [a]) (hl : l.Nodup) : m.Nodup := by
  cases m with
  | nil => exact List.nodup_nil
  | cons b m' =>
    simp only [List.cons_append, List.cons.injEq] at h
    obtain ⟨hab, hm⟩ := h
    subst hab
    have hnd : (m' ++ [a]).Nodup := by
      rw [← hm]
      exact hl
    rw [List.nodup_append] at hnd
    exact List.nodup_cons.2 ⟨fun ha => hnd.2.2 a ha a (List.mem_singleton_self a) rfl, hnd.1⟩

theorem vertices_ofSimpleGraphWalk {u v : V(G)} (q : G.toSimpleGraph.Walk u v) :
    (Walk.ofSimpleGraphWalk (G := G) q).vertices = q.support.map Subtype.val := by
  induction q with
  | nil => simp [Walk.ofSimpleGraphWalk, Walk.vertices]
  | cons h p ih =>
    simp only [Walk.ofSimpleGraphWalk, Walk.vertices, SimpleGraph.Walk.support_cons,
      List.map_cons, ih]

theorem ofSimpleGraphWalk_length_eq {u v : V(G)} (q : G.toSimpleGraph.Walk u v) :
    (Walk.ofSimpleGraphWalk (G := G) q).length = q.length := by
  induction q with
  | nil => rfl
  | cons h p ih =>
    simp only [Walk.ofSimpleGraphWalk, Walk.length_cons, SimpleGraph.Walk.length_cons, ih]

/-- Every chosen edge of the lift is an edge at a simple step whose end pair occurs in `q`. -/
private theorem lift_mem_edges {u v : V(G)} (q : G.toSimpleGraph.Walk u v) {f : β}
    (hf : f ∈ (Walk.ofSimpleGraphWalk (G := G) q).edges) :
    ∃ x y : V(G), G.IsLink f x y ∧ s(x, y) ∈ q.edges := by
  induction q with
  | nil => simp [Walk.ofSimpleGraphWalk] at hf
  | @cons a b c h p ih =>
    simp only [Walk.ofSimpleGraphWalk, Walk.edges_cons, List.mem_cons] at hf
    rcases hf with rfl | hf
    · exact ⟨a, b, Walk.chooseAdjacentEdge_isLink h, by simp [SimpleGraph.Walk.edges_cons]⟩
    · obtain ⟨x, y, hxy, hmem⟩ := ih hf
      exact ⟨x, y, hxy, by simp [SimpleGraph.Walk.edges_cons, hmem]⟩

theorem ofSimpleGraphWalk_edges_nodup {u v : V(G)} (q : G.toSimpleGraph.Walk u v)
    (hq : q.edges.Nodup) : (Walk.ofSimpleGraphWalk (G := G) q).edges.Nodup := by
  induction q with
  | nil => simp [Walk.ofSimpleGraphWalk]
  | @cons a b c h p ih =>
    rw [SimpleGraph.Walk.edges_cons] at hq
    obtain ⟨hnot, hp⟩ := List.nodup_cons.1 hq
    simp only [Walk.ofSimpleGraphWalk, Walk.edges_cons]
    refine List.nodup_cons.2 ⟨fun hmem => ?_, ih hp⟩
    obtain ⟨x, y, hxy, hm⟩ := lift_mem_edges p hmem
    have hlink := Walk.chooseAdjacentEdge_isLink (G := G) h
    have h1 := (hlink.isLink_iff_sym2_eq).1 hxy
    have h2 : Sym2.map Subtype.val s(a, b) = Sym2.map Subtype.val s(x, y) := by
      rw [Sym2.map_mk, Sym2.map_mk]
      exact h1
    have h3 : s(a, b) = s(x, y) := Sym2.map.injective Subtype.val_injective h2
    exact hnot (h3 ▸ hm)

/-- Lift of a closed simple cycle: the lifted closed walk has a nodup list of departures. -/
private theorem lift_tails_nodup {u : V(G)} (q : G.toSimpleGraph.Walk u u)
    (hq : q.support.tail.Nodup) : (Walk.ofSimpleGraphWalk (G := G) q).tails.Nodup := by
  have hs : (u : α) :: q.support.tail.map Subtype.val = q.support.map Subtype.val := by
    rw [← List.map_cons, SimpleGraph.Walk.cons_tail_support]
  have hv : (Walk.ofSimpleGraphWalk (G := G) q).vertices = (u : α) :: q.support.tail.map Subtype.val := by
    rw [vertices_ofSimpleGraphWalk, hs]
  have h : (u : α) :: q.support.tail.map Subtype.val =
      (Walk.ofSimpleGraphWalk (G := G) q).tails ++ [(u : α)] :=
    hv.symm.trans (vertices_eq_tails_append _)
  exact nodup_of_cons_eq_append_singleton h (hq.map Subtype.val_injective)

/-- An elementary simple cycle, all of whose vertices lie in `S`, gives a cycle of `G` in `S`. -/
theorem hasCycleOn_of_simple_cycle {u : V(G)} {S : Set α} (q : G.toSimpleGraph.Walk u u)
    (hq : q.IsCycle) (hS : ∀ x ∈ q.support, (x : α) ∈ S) : G.HasCycleOn S := by
  have hnonempty : 0 < (Walk.ofSimpleGraphWalk (G := G) q).length := by
    rw [ofSimpleGraphWalk_length_eq]
    have := hq.three_le_length
    omega
  have htrail : (Walk.ofSimpleGraphWalk (G := G) q).IsTrail :=
    ofSimpleGraphWalk_edges_nodup q ((SimpleGraph.Walk.isTrail_def _).1 hq.isTrail)
  let C : Graph.Walk.Cycle (G := G) :=
    { base := (u : α), walk := Walk.ofSimpleGraphWalk (G := G) q,
      nonempty := hnonempty, trail := htrail,
      simple := lift_tails_nodup q hq.support_nodup }
  refine ⟨C, ?_⟩
  intro x hx
  · have hx0 : x ∈ (Walk.ofSimpleGraphWalk (G := G) q).tails := by
      rw [Graph.Walk.Cycle.vertexSupport_eq_tails] at hx; exact hx
    have hx' : x ∈ (Walk.ofSimpleGraphWalk (G := G) q).vertices := by
      rw [vertices_eq_tails_append]
      exact List.mem_append_left _ hx0
    rw [vertices_ofSimpleGraphWalk, List.mem_map] at hx'
    obtain ⟨y, hy, rfl⟩ := hx'
    exact hS y hy

/-- An elementary cycle of the simple graph induced on `S` lifts to an elementary cycle of `G`
with vertex support in `S` (CCI `hasCycleOn_of_induce_isCycle`, batch 2 item B2). -/
theorem hasCycleOn_of_induce_isCycle (G : Graph α β) {S : Set α}
    {v : {x : V(G) | (x : α) ∈ S}}
    (c : (G.toSimpleGraph.induce {x : V(G) | (x : α) ∈ S}).Walk v v) (hc : c.IsCycle) :
    G.HasCycleOn S := by
  let f : G.toSimpleGraph.induce {x : V(G) | (x : α) ∈ S} ↪g G.toSimpleGraph :=
    SimpleGraph.Embedding.induce _
  have hq : (c.map f.toHom).IsCycle := hc.map f.injective
  refine hasCycleOn_of_simple_cycle (c.map f.toHom) hq ?_
  intro x hx
  rw [SimpleGraph.Walk.support_map, List.mem_map] at hx
  obtain ⟨y, _, rfl⟩ := hx
  exact y.2

/-- Induced-subgraph form: if the simple graph induced on `S` is not acyclic, then `S` contains
an elementary cycle of `G`. -/
theorem hasCycleOn_of_not_isAcyclic_induce (G : Graph α β) {S : Set α}
    (h : ¬ (G.toSimpleGraph.induce {x : V(G) | (x : α) ∈ S}).IsAcyclic) :
    G.HasCycleOn S := by
  by_contra hno
  apply h
  intro v c hc
  exact hno (hasCycleOn_of_induce_isCycle G c hc)

end Graph
