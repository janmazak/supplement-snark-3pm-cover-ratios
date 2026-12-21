module

public import Cubic.Multigraph.Walk
public import Cubic.Multigraph.CyclicConnectivity
public import Cubic.Multigraph.Handshake

@[expose] public section

/-!
# Incidence counts along elementary cycles

For a loopless multigraph, an elementary cycle meets each vertex of its support in exactly two
traversed edge ends, and no other vertex. Parallel edges are counted separately, so a digon
contributes two edges at each of its two vertices.

The second part gives the selection form used by certificates. The edge set of an elementary
cycle (loops allowed) is a finite nonempty set of edges whose ends lie on the cycle's vertex
support, and its selected degree is `2` on that support and `0` elsewhere. Hence it is a
path-cycle state of the multigraph viewed as a multipole with no terminals. A vertex set `S`
with `G.HasCycleOn S` therefore yields a nonempty path-cycle state inside `E(G.induce S)`.
-/

namespace Graph

open scoped Classical

universe u v

variable {α : Type u} {β : Type v} {G : Graph α β}

/-- The vertex list of a walk is its departure list followed by its end. -/
theorem vertices_eq_tails_append {x y : α} (p : G.Walk x y) :
    p.vertices = p.tails ++ [y] := by
  induction p with
  | nil u => simp [Graph.Walk.vertices, Graph.Walk.tails]
  | @cons a b c e h p ih => simp [Graph.Walk.vertices, Graph.Walk.tails, ih]

/-- Edge-end counting along a walk: the number of traversed edges incident to `v`, plus the
endpoints equal to `v`, is twice the number of visits of `v`. -/
theorem countP_incident_add_ends (hnl : ∀ {e : β} {x z : α}, G.IsLink e x z → x ≠ z)
    {x y : α} (p : G.Walk x y) (v : α) :
    p.edges.countP (fun e => decide (G.Inc e v)) + (if v = x then 1 else 0) +
        (if v = y then 1 else 0) =
      2 * p.vertices.countP (fun u => decide (v = u)) := by
  induction p with
  | nil u =>
    simp only [Graph.Walk.edges, Graph.Walk.vertices, List.countP_nil, List.countP_cons,
      List.countP_nil]
    by_cases hvu : v = u <;> simp [hvu]
  | @cons a b c e h p ih =>
    have hab : a ≠ b := hnl h
    have hinc : G.Inc e v ↔ v = a ∨ v = b := by
      constructor
      · intro hi
        exact hi.eq_or_eq_of_isLink h
      · rintro (rfl | rfl)
        · exact h.inc_left
        · exact h.inc_right
    have hsplit : (if v = a ∨ v = b then 1 else 0) =
        (if v = a then 1 else 0) + (if v = b then 1 else 0) := by
      by_cases hva : v = a <;> by_cases hvb : v = b <;> simp_all
    simp only [Graph.Walk.edges, Graph.Walk.vertices, List.countP_cons, decide_eq_true_eq,
      hinc] at ih ⊢
    omega

/-- Closed walks: each traversed edge incident to `v` is counted once per departure. -/
theorem countP_incident_closed (hnl : ∀ {e : β} {x z : α}, G.IsLink e x z → x ≠ z)
    {b : α} (p : G.Walk b b) (v : α) :
    p.edges.countP (fun e => decide (G.Inc e v)) =
      2 * p.tails.countP (fun u => decide (v = u)) := by
  have h := countP_incident_add_ends hnl p v
  rw [vertices_eq_tails_append p, List.countP_append] at h
  simp only [List.countP_cons, List.countP_nil, decide_eq_true_eq, zero_add] at h
  split_ifs at h <;> omega

/-- A nodup list has exactly one copy of each of its members under `countP`. -/
theorem countP_eq_ite_of_nodup {l : List α} (hl : l.Nodup) (v : α) :
    l.countP (fun u => decide (v = u)) = if v ∈ l then 1 else 0 := by
  induction l with
  | nil => simp
  | cons a l ih =>
    rw [List.nodup_cons] at hl
    rw [List.countP_cons, ih hl.2]
    by_cases hva : v = a
    · subst hva
      have hnot : v ∉ l := hl.1
      simp [hnot]
    · have hiff : v ∈ a :: l ↔ v ∈ l := by
        simp [hva]
      simp [hva, hiff]

/-- An elementary cycle of a loopless multigraph has exactly two incident edge ends at each vertex
of its support, and none elsewhere. -/
theorem Walk.Cycle.countP_incident (hnl : ∀ {e : β} {x z : α}, G.IsLink e x z → x ≠ z)
    (C : Graph.Walk.Cycle (G := G)) (v : α) :
    C.walk.edges.countP (fun e => decide (G.Inc e v)) =
      if v ∈ C.vertexSupport then 2 else 0 := by
  rw [countP_incident_closed hnl C.walk v, countP_eq_ite_of_nodup C.simple v]
  by_cases hv : v ∈ C.walk.tails
  · have hmem : v ∈ C.vertexSupport := by
      rw [Graph.Walk.Cycle.vertexSupport_eq_tails]; exact hv
    simp [hv, hmem]
  · have hmem : v ∉ C.vertexSupport := by
      rw [Graph.Walk.Cycle.vertexSupport_eq_tails]; exact hv
    simp [hv, hmem]

/-- Every edge of a walk has both of its ends among the vertices of the walk. -/
theorem exists_isLink_mem_vertices_of_mem_edges {x y : α} (p : G.Walk x y) {e : β}
    (he : e ∈ p.edges) : ∃ a b : α, G.IsLink e a b ∧ a ∈ p.vertices ∧ b ∈ p.vertices := by
  induction p with
  | nil u => simp [Graph.Walk.edges] at he
  | @cons a b c f h p ih =>
    simp only [Graph.Walk.edges, List.mem_cons] at he
    rcases he with rfl | he
    · exact ⟨a, b, h, by simp [Graph.Walk.vertices],
        by simp [Graph.Walk.vertices, p.start_mem_vertices]⟩
    · obtain ⟨u, w, huw, hu, hw⟩ := ih he
      exact ⟨u, w, huw, by simp [Graph.Walk.vertices, hu], by simp [Graph.Walk.vertices, hw]⟩

/-- The selected-degree summand of one edge at `v`, namely its incidence indicator plus its loop
indicator, equals the number of ends of the edge at `v`. A loop has two ends at its vertex. -/
theorem contrib_eq_ends {e : β} {a b v : α} (h : G.IsLink e a b) :
    ((if G.Inc e v then 1 else 0) + (if G.IsLoopAt e v then 1 else 0) : ℕ) =
      (if v = a then 1 else 0) + (if v = b then 1 else 0) := by
  have hinc : G.Inc e v ↔ v = a ∨ v = b := by
    constructor
    · intro hi
      exact hi.eq_or_eq_of_isLink h
    · rintro (rfl | rfl)
      · exact h.inc_left
      · exact h.inc_right
  have hloop : G.IsLoopAt e v ↔ v = a ∧ v = b := by
    constructor
    · intro hl
      have h1 : a = v := (h.left_eq_or_eq hl).elim id id
      have h2 : b = v := (h.symm.left_eq_or_eq hl).elim id id
      exact ⟨h1.symm, h2.symm⟩
    · rintro ⟨rfl, rfl⟩
      exact h
  simp only [hinc, hloop]
  split_ifs <;> first | rfl | (exfalso; tauto)

/-- Edge-end count along a walk, with loops allowed: the selected-degree summands of its edges at
`v`, plus the endpoints equal to `v`, is twice the number of visits of `v`. -/
theorem sum_contrib_add_ends {x y : α} (p : G.Walk x y) (v : α) :
    (p.edges.map (fun e =>
        ((if G.Inc e v then 1 else 0) + (if G.IsLoopAt e v then 1 else 0) : ℕ))).sum +
      (if v = x then 1 else 0) + (if v = y then 1 else 0) =
      2 * p.vertices.countP (fun u => decide (v = u)) := by
  induction p with
  | nil u =>
    simp only [Graph.Walk.edges, Graph.Walk.vertices, List.map_nil, List.sum_nil,
      List.countP_cons, List.countP_nil, decide_eq_true_eq]
    by_cases hvu : v = u <;> simp [hvu]
  | @cons a b c e h p ih =>
    simp only [Graph.Walk.edges, Graph.Walk.vertices, List.map_cons, List.sum_cons,
      List.countP_cons, decide_eq_true_eq] at ih ⊢
    rw [contrib_eq_ends h]
    omega

/-- The edge identities of an elementary cycle form a finite set. -/
theorem Walk.Cycle.edgeSupport_finite (C : Graph.Walk.Cycle (G := G)) : C.edgeSupport.Finite := by
  show {e | e ∈ C.walk.edges}.Finite
  exact List.finite_toSet _

/-- The edge set of an elementary cycle is nonempty, since the cycle has positive length. -/
theorem Walk.Cycle.edgeSupport_nonempty (C : Graph.Walk.Cycle (G := G)) : C.edgeSupport.Nonempty := by
  have hpos := C.nonempty
  rw [Graph.Walk.length_eq_edges_length] at hpos
  obtain ⟨e, he⟩ := List.exists_mem_of_length_pos hpos
  exact ⟨e, he⟩

/-- Each edge of an elementary cycle has two ends, both on the cycle's vertex support. -/
theorem Walk.Cycle.exists_isLink_of_mem_edgeSupport (C : Graph.Walk.Cycle (G := G)) {e : β}
    (he : e ∈ C.edgeSupport) :
    ∃ a b : α, G.IsLink e a b ∧ a ∈ C.vertexSupport ∧ b ∈ C.vertexSupport :=
  exists_isLink_mem_vertices_of_mem_edges C.walk he

/-- The edge set of an elementary cycle lies in the edge set of the multigraph. -/
theorem Walk.Cycle.edgeSupport_subset_edgeSet (C : Graph.Walk.Cycle (G := G)) :
    C.edgeSupport ⊆ E(G) := by
  intro e he
  obtain ⟨a, b, hab, -, -⟩ := C.exists_isLink_of_mem_edgeSupport he
  exact hab.edge_mem

/-- Every end of an edge of an elementary cycle lies on the cycle's vertex support. -/
theorem Walk.Cycle.inc_mem_vertexSupport (C : Graph.Walk.Cycle (G := G)) {e : β} {x : α}
    (he : e ∈ C.edgeSupport) (hx : G.Inc e x) : x ∈ C.vertexSupport := by
  obtain ⟨a, b, hab, ha, hb⟩ := C.exists_isLink_of_mem_edgeSupport he
  rcases hx.eq_or_eq_of_isLink hab with h | h
  · rw [h]; exact ha
  · rw [h]; exact hb

/-- Selected degree of an elementary cycle's edge set: `2` at each vertex of the cycle, `0` at
every other vertex. Loops count twice, as in `Graph.selectedDegree`. -/
theorem Walk.Cycle.selectedDegree_edgeSupport (C : Graph.Walk.Cycle (G := G)) (v : α) :
    G.selectedDegree C.edgeSupport v = if v ∈ C.vertexSupport then 2 else 0 := by
  classical
  have hfin := C.edgeSupport_finite
  have hset : hfin.toFinset = C.walk.edges.toFinset := by
    ext e
    simp [Set.Finite.mem_toFinset, Walk.Cycle.edgeSupport, Graph.Walk.edgeSupport]
  rw [G.selectedDegree_eq_sum hfin v, hset, List.sum_toFinset _ C.trail]
  have hsum := sum_contrib_add_ends C.walk v
  rw [Graph.vertices_eq_tails_append C.walk, List.countP_append] at hsum
  simp only [List.countP_cons, List.countP_nil, decide_eq_true_eq, zero_add] at hsum
  rw [countP_eq_ite_of_nodup C.simple v] at hsum
  rw [Graph.Walk.Cycle.vertexSupport_eq_tails]
  simp only [Set.mem_ofPred_eq]
  split_ifs at hsum ⊢ <;> omega

/-- The edge set of an elementary cycle is a path-cycle state of the multigraph viewed as a
multipole with no terminals: finite, inside the edge set, with selected degree `0` or `2`
everywhere. -/
theorem Walk.Cycle.isPathCycleState_edgeSupport (C : Graph.Walk.Cycle (G := G)) :
    G.toMultipole.IsPathCycleState C.edgeSupport := by
  refine ⟨C.edgeSupport_subset_edgeSet, C.edgeSupport_finite, fun x _ => ?_⟩
  show G.selectedDegree C.edgeSupport x = 0 ∨ G.selectedDegree C.edgeSupport x = 2
  rw [C.selectedDegree_edgeSupport x]
  split_ifs <;> simp

/-- The edge set of an elementary cycle inside a vertex set containing its vertex support lies in
the edge set of the induced multigraph `G.induce S`. -/
theorem Walk.Cycle.edgeSupport_subset_induce (C : Graph.Walk.Cycle (G := G)) {S : Set α}
    (hS : C.vertexSupport ⊆ S) : C.edgeSupport ⊆ E(G.induce S) := by
  intro e he
  obtain ⟨a, b, hab, ha, hb⟩ := C.exists_isLink_of_mem_edgeSupport he
  rw [Graph.edgeSet_induce]
  exact ⟨a, b, hab, hS ha, hS hb⟩

/-- If `S` carries an elementary cycle, the induced multigraph `G.induce S` has a nonempty
path-cycle state: the edge set of that cycle, with every selected degree `0` or `2`. -/
theorem HasCycleOn.exists_isPathCycleState {S : Set α} (h : G.HasCycleOn S) :
    ∃ T : Set β, T ⊆ E(G.induce S) ∧ T.Nonempty ∧ G.toMultipole.IsPathCycleState T := by
  obtain ⟨C, hC⟩ := h
  exact ⟨C.edgeSupport, C.edgeSupport_subset_induce hC, C.edgeSupport_nonempty,
    C.isPathCycleState_edgeSupport⟩

end Graph
