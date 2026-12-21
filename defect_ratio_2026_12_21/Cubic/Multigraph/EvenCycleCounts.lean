module

public import Cubic.Multigraph.Decomposition
public import Cubic.Multigraph.Degree
public import Cubic.Multigraph.CycleIncidence
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.Fintype.Card
public import Mathlib.SetTheory.Cardinal.Finite

@[expose] public section

/-!
# Position-indexed cycles and degrees of even cycle decompositions

General facts for `Graph.Walk.Cycle` and `Graph.EvenCycleDecomposition` on multigraphs:

* `Graph.cvert`, `Graph.cedge`, `Graph.cycleNext`, `Graph.cyclePrev`: position-indexed departure
  vertices and edges of an elementary cycle, with cyclic successor and predecessor on positions.
* `Graph.EvenCycleDecomposition.card_edgeSet_eq_sum_lengths`: the edge count is the sum of the
  cycle lengths (no finiteness hypothesis).
* `Graph.EvenCycleDecomposition.degree_eq_two_mul_card_through`: for a loopless graph, the degree
  of a vertex is twice the number of decomposition cycles through it.
* `Graph.EvenCycleDecomposition.isLoopless`: an even cycle decomposition has no loops.
-/

namespace Graph

open Classical

universe u v

variable {α : Type u} {β : Type v} {G : Graph α β}

/-- Cyclic successor of a position. -/
def cycleNext {n : ℕ} (i : Fin n) : Fin n :=
  ⟨(i.val + 1) % n, Nat.mod_lt _ (Nat.zero_lt_of_lt i.2)⟩

/-- Cyclic predecessor of a position. -/
def cyclePrev {n : ℕ} (i : Fin n) : Fin n :=
  ⟨(i.val + n - 1) % n, Nat.mod_lt _ (Nat.zero_lt_of_lt i.2)⟩

section Positions

variable {n : ℕ}

theorem cycleNext_ne (hn : 2 ≤ n) (i : Fin n) : cycleNext i ≠ i := by
  intro h
  have he := congrArg Fin.val h
  simp only [cycleNext] at he
  have hi := i.isLt
  by_cases hlast : i.val + 1 < n
  · rw [Nat.mod_eq_of_lt hlast] at he
    omega
  · have : i.val + 1 = n := by omega
    rw [this, Nat.mod_self] at he
    omega

theorem cycleNext_cyclePrev (hn : 2 ≤ n) (i : Fin n) : cycleNext (cyclePrev i) = i := by
  apply Fin.ext
  simp only [cycleNext, cyclePrev]
  have hi := i.isLt
  by_cases hzero : i.val = 0
  · simp only [hzero, Nat.zero_add]
    rw [Nat.mod_eq_of_lt (by omega : n - 1 < n)]
    have : n - 1 + 1 = n := by omega
    rw [this, Nat.mod_self]
  · have hp : i.val + n - 1 = (i.val - 1) + n := by omega
    rw [hp, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega : i.val - 1 < n)]
    have : i.val - 1 + 1 = i.val := by omega
    rw [this, Nat.mod_eq_of_lt hi]

theorem cyclePrev_cycleNext (hn : 2 ≤ n) (i : Fin n) : cyclePrev (cycleNext i) = i := by
  apply Fin.ext
  simp only [cycleNext, cyclePrev]
  have hi := i.isLt
  by_cases h : i.val + 1 < n
  · rw [Nat.mod_eq_of_lt h]
    have : i.val + 1 + n - 1 = i.val + n := by omega
    rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt hi]
  · have he : i.val + 1 = n := by omega
    rw [he, Nat.mod_self]
    have : 0 + n - 1 = i.val := by omega
    rw [this, Nat.mod_eq_of_lt hi]

theorem cycleNext_injective (hn : 2 ≤ n) : Function.Injective (@cycleNext n) := by
  intro i j h
  have ii := cyclePrev_cycleNext hn i
  have jj := cyclePrev_cycleNext hn j
  rw [← ii, ← jj, h]

theorem cyclePrev_ne (hn : 2 ≤ n) (i : Fin n) : cyclePrev i ≠ i := by
  intro h
  have he := cycleNext_cyclePrev hn i
  rw [h] at he
  exact cycleNext_ne hn i he

end Positions

section Walks

variable {x y : α}

theorem length_tails (p : G.Walk x y) : p.tails.length = p.length := by
  induction p with
  | nil x => simp [Graph.Walk.tails, Graph.Walk.length]
  | cons e h p ih => simp [Graph.Walk.tails, Graph.Walk.length, ih]

theorem length_edges' (p : G.Walk x y) : p.edges.length = p.length :=
  (Graph.Walk.length_eq_edges_length p).symm

theorem tails_getElem?_zero (p : G.Walk x y) (h : 0 < p.length) :
    p.tails[0]? = some x := by
  cases p with
  | nil x => simp [Graph.Walk.length] at h
  | cons e hl p => simp [Graph.Walk.tails]

theorem vertices_getElem?_tails (p : G.Walk x y) {i : ℕ} (hi : i < p.length) :
    p.vertices[i]? = p.tails[i]? := by
  rw [vertices_eq_tails_append, List.getElem?_append_left (by rw [length_tails]; exact hi)]

theorem vertices_getElem?_length (p : G.Walk x y) :
    p.vertices[p.length]? = some y := by
  rw [vertices_eq_tails_append, List.getElem?_append_right (by rw [length_tails]),
    length_tails]
  simp

/-- Consecutive departure vertices and the edge between them, in `getElem?` form. -/
theorem isLink_of_getElem? (p : G.Walk x y) :
    ∀ (i : ℕ) (e : β) (u w : α), p.edges[i]? = some e → p.vertices[i]? = some u →
      p.vertices[i + 1]? = some w → G.IsLink e u w := by
  induction p with
  | nil x => intro i e u w he _ _; simp [Graph.Walk.edges] at he
  | @cons a b c f h p ih =>
    intro i e' u w he hu hw
    cases i with
    | zero =>
      simp only [Graph.Walk.edges_cons, List.getElem?_cons_zero, Option.some.injEq] at he
      simp only [Graph.Walk.vertices, List.getElem?_cons_zero, Option.some.injEq] at hu
      have hw' : p.vertices[0]? = some w := by
        simpa [Graph.Walk.vertices, List.getElem?_cons_succ] using hw
      have hstart : p.vertices[0]? = some b := by
        cases p with
        | nil z => simp [Graph.Walk.vertices]
        | cons g hg q => simp [Graph.Walk.vertices]
      rw [hstart] at hw'
      cases hw'
      subst he hu
      exact h
    | succ k =>
      simp only [Graph.Walk.edges_cons, List.getElem?_cons_succ] at he
      simp only [Graph.Walk.vertices, List.getElem?_cons_succ] at hu hw
      exact ih k e' u w he hu hw

end Walks

/-- Position-indexed departure vertices of a cycle. -/
def cvert (C : Graph.Walk.Cycle (G := G)) (i : Fin C.walk.length) : α :=
  C.walk.tails[i.val]'(by rw [length_tails]; exact i.2)

/-- Position-indexed edge identities of a cycle. -/
def cedge (C : Graph.Walk.Cycle (G := G)) (i : Fin C.walk.length) : β :=
  C.walk.edges[i.val]'(by rw [length_edges']; exact i.2)

section Cycles

variable (C : Graph.Walk.Cycle (G := G))

theorem cvert_getElem? (i : Fin C.walk.length) : C.walk.tails[i.val]? = some (cvert C i) := by
  simp [cvert]

theorem cedge_getElem? (i : Fin C.walk.length) : C.walk.edges[i.val]? = some (cedge C i) := by
  simp [cedge]

theorem cycle_length_pos : 0 < C.walk.length := C.nonempty

theorem cvert_injective : Function.Injective (cvert C) := by
  intro i j h
  apply Fin.ext
  exact (List.Nodup.getElem_inj_iff C.simple).mp h

theorem cedge_injective : Function.Injective (cedge C) := by
  intro i j h
  apply Fin.ext
  exact (List.Nodup.getElem_inj_iff C.trail).mp h

/-- The vertex of position `cycleNext i` is the departure vertex after step `i`, closing at the base. -/
theorem vertex_cycleNext_eq (i : Fin C.walk.length) :
    C.walk.vertices[i.val + 1]? = some (cvert C (cycleNext i)) := by
  have hn := cycle_length_pos C
  by_cases hlast : i.val + 1 < C.walk.length
  · rw [vertices_getElem?_tails _ hlast]
    have hval : (cycleNext i).val = i.val + 1 := by
      simp only [cycleNext]
      exact Nat.mod_eq_of_lt hlast
    have h := cvert_getElem? C (cycleNext i)
    rw [hval] at h
    exact h
  · have hval : i.val + 1 = C.walk.length := by have := i.2; omega
    have hz : (cycleNext i).val = 0 := by
      simp only [cycleNext]
      rw [hval, Nat.mod_self]
    have h0 : C.walk.tails[(cycleNext i).val]? = some C.base := by
      rw [hz]; exact tails_getElem?_zero C.walk hn
    have hc : cvert C (cycleNext i) = C.base := by
      have h := cvert_getElem? C (cycleNext i)
      rw [h0] at h
      exact (Option.some.inj h).symm
    rw [hval, hc]
    exact vertices_getElem?_length C.walk

/-- Each step of a cycle is an edge joining its departure vertex to the next position's vertex. -/
theorem isLink_cedge (i : Fin C.walk.length) :
    G.IsLink (cedge C i) (cvert C i) (cvert C (cycleNext i)) := by
  have hu : C.walk.vertices[i.val]? = some (cvert C i) := by
    rw [vertices_getElem?_tails _ i.2]
    exact cvert_getElem? C i
  exact isLink_of_getElem? C.walk i.val _ _ _ (cedge_getElem? C i) hu
    (vertex_cycleNext_eq C i)

/-- The two incidences of the edge at position `i` are the two endpoints of that step. -/
theorem inc_cedge_iff (i : Fin C.walk.length) (v : α) :
    G.Inc (cedge C i) v ↔ v = cvert C i ∨ v = cvert C (cycleNext i) := by
  constructor
  · intro h
    exact h.eq_or_eq_of_isLink (isLink_cedge C i)
  · rintro (rfl | rfl)
    · exact (isLink_cedge C i).inc_left
    · exact (isLink_cedge C i).inc_right

theorem mem_vertexSupport_iff (v : α) :
    v ∈ C.vertexSupport ↔ ∃ i : Fin C.walk.length, cvert C i = v := by
  rw [Graph.Walk.Cycle.vertexSupport_eq_tails, Set.mem_ofPred_eq]
  constructor
  · intro hv
    obtain ⟨k, hk, hkv⟩ := List.mem_iff_getElem.mp hv
    exact ⟨⟨k, by rw [← length_tails]; exact hk⟩, hkv⟩
  · rintro ⟨i, rfl⟩
    exact List.getElem_mem _

theorem mem_edgeSupport_iff (e : β) :
    e ∈ C.edgeSupport ↔ ∃ i : Fin C.walk.length, cedge C i = e := by
  constructor
  · intro he
    obtain ⟨k, hk, hke⟩ := List.mem_iff_getElem.mp he
    exact ⟨⟨k, by rw [← length_edges']; exact hk⟩, hke⟩
  · rintro ⟨i, rfl⟩
    exact List.getElem_mem _

end Cycles


/-- Every even nonempty elementary cycle has length at least two. -/
theorem two_le_length_of_even (C : Graph.Walk.Cycle (G := G)) (hev : Even C.walk.length) :
    2 ≤ C.walk.length := by
  have hpos := cycle_length_pos C
  obtain ⟨m, hm⟩ := hev
  omega

/-- Position `(i, k)` of a decomposition gives the edge `k` of cycle `i`. -/
def sigmaEdge (D : Graph.EvenCycleDecomposition G)
    (p : Σ i : Fin D.count, Fin (D.cycles i).walk.length) : β :=
  cedge (D.cycles p.1) p.2

theorem sigmaEdge_mem (D : Graph.EvenCycleDecomposition G)
    (p : Σ i : Fin D.count, Fin (D.cycles i).walk.length) : sigmaEdge D p ∈ E(G) := by
  apply Graph.Walk.edge_mem_of_mem_edges (D.cycles p.1).walk
  exact List.getElem_mem _

theorem sigmaEdge_bijective (D : Graph.EvenCycleDecomposition G) :
    Function.Bijective (fun p => (⟨sigmaEdge D p, sigmaEdge_mem D p⟩ : E(G))) := by
  constructor
  · rintro ⟨i, k⟩ ⟨j, l⟩ h
    have he : sigmaEdge D ⟨i, k⟩ = sigmaEdge D ⟨j, l⟩ := congrArg Subtype.val h
    have hi : sigmaEdge D ⟨i, k⟩ ∈ (D.cycles i).walk.edges := List.getElem_mem _
    have hj : sigmaEdge D ⟨i, k⟩ ∈ (D.cycles j).walk.edges := by
      rw [he]
      exact List.getElem_mem _
    have hij : i = j := D.unique hi hj
    subst hij
    have hkl : k = l := cedge_injective (D.cycles i) he
    subst hkl
    rfl
  · rintro ⟨e, he⟩
    have hcov := (D.covers e).mp he
    obtain ⟨i, hi⟩ := hcov
    obtain ⟨k, hk, hke⟩ := List.mem_iff_getElem.mp hi
    refine ⟨⟨i, ⟨k, by rw [← length_edges']; exact hk⟩⟩, ?_⟩
    apply Subtype.ext
    exact hke

/-- The edge count is the sum of the cycle lengths. -/
theorem card_edgeSet_eq_sum_lengths (D : Graph.EvenCycleDecomposition G) :
    Nat.card E(G) = ∑ i : Fin D.count, (D.cycles i).walk.length := by
  have hb := sigmaEdge_bijective D
  have h := Nat.card_congr (Equiv.ofBijective _ hb)
  rw [Nat.card_sigma] at h
  rw [← h]
  simp

open Classical in
/-- Positions of cycle `C` whose step touches `v`: the departure at `v` and its predecessor. -/
theorem card_positions_eq_two (C : Graph.Walk.Cycle (G := G)) (hC : 2 ≤ C.walk.length) (v : α)
    (hv : v ∈ C.vertexSupport) :
    (Finset.univ.filter (fun k : Fin C.walk.length =>
      v = cvert C k ∨ v = cvert C (cycleNext k))).card = 2 := by
  obtain ⟨k0, hk0⟩ := (mem_vertexSupport_iff C v).mp hv
  have hset : Finset.univ.filter (fun k : Fin C.walk.length =>
      v = cvert C k ∨ v = cvert C (cycleNext k)) = {k0, cyclePrev k0} := by
    ext k
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_singleton]
    constructor
    · rintro (h | h)
      · left
        exact cvert_injective C (h.symm.trans hk0.symm)
      · right
        have hnext : cycleNext k = k0 := cvert_injective C (h.symm.trans hk0.symm)
        rw [← cyclePrev_cycleNext hC k, hnext]
    · rintro (rfl | rfl)
      · exact Or.inl hk0.symm
      · exact Or.inr (by rw [cycleNext_cyclePrev hC k0]; exact hk0.symm)
  rw [hset, Finset.card_pair (cyclePrev_ne hC k0).symm]

open Classical in
theorem card_positions_eq_zero (C : Graph.Walk.Cycle (G := G)) (v : α)
    (hv : v ∉ C.vertexSupport) :
    (Finset.univ.filter (fun k : Fin C.walk.length =>
      v = cvert C k ∨ v = cvert C (cycleNext k))).card = 0 := by
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro k _ hk
  have hmem : ∀ j : Fin C.walk.length, cvert C j ∈ C.vertexSupport := fun j =>
    (mem_vertexSupport_iff C _).mpr ⟨j, rfl⟩
  rcases hk with h | h
  · exact hv (h ▸ hmem k)
  · exact hv (h ▸ hmem _)

/-- The incident edges at `v`, indexed by positions of the decomposition. -/
def IncPositions (D : Graph.EvenCycleDecomposition G) (v : α)
    (p : Σ i : Fin D.count, Fin (D.cycles i).walk.length) : Prop :=
  v = cvert (D.cycles p.1) p.2 ∨ v = cvert (D.cycles p.1) (cycleNext p.2)

open Classical in
theorem natCard_inc_eq_positions (D : Graph.EvenCycleDecomposition G) (v : α) :
    Nat.card {e : β // G.Inc e v} = Nat.card {p // IncPositions D v p} := by
  let g : {p // IncPositions D v p} → {e : β // G.Inc e v} :=
    fun p => ⟨sigmaEdge D p.1, (inc_cedge_iff _ _ v).mpr p.2⟩
  have hinj : Function.Injective g := by
    intro a b h
    have h1 : sigmaEdge D a.1 = sigmaEdge D b.1 := congrArg Subtype.val h
    have h2 : a.1 = b.1 := (sigmaEdge_bijective D).1 (Subtype.ext h1)
    exact Subtype.ext h2
  have hsurj : Function.Surjective g := by
    rintro ⟨e, he⟩
    obtain ⟨p, hp⟩ := (sigmaEdge_bijective D).2 ⟨e, he.edge_mem⟩
    have hpe : sigmaEdge D p = e := congrArg Subtype.val hp
    refine ⟨⟨p, ?_⟩, Subtype.ext hpe⟩
    have := he
    rw [← hpe] at this
    exact (inc_cedge_iff _ _ v).mp this
  exact (Nat.card_congr (Equiv.ofBijective g ⟨hinj, hsurj⟩)).symm

open Classical in
theorem natCard_positions_eq_sum (D : Graph.EvenCycleDecomposition G) (v : α) :
    Nat.card {p // IncPositions D v p} =
      ∑ i : Fin D.count, (if v ∈ (D.cycles i).vertexSupport then 2 else 0) := by
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype, Finset.card_eq_sum_ones]
  have hset : (Finset.univ.filter (IncPositions D v)) =
      Finset.univ.sigma (fun i => Finset.univ.filter (fun k : Fin (D.cycles i).walk.length =>
        v = cvert (D.cycles i) k ∨ v = cvert (D.cycles i) (cycleNext k))) := by
    ext ⟨i, k⟩
    simp [IncPositions]
  rw [hset, Finset.sum_sigma]
  apply Finset.sum_congr rfl
  intro i _
  by_cases hv : v ∈ (D.cycles i).vertexSupport
  · rw [ite_eq_left hv, Finset.sum_const, smul_eq_mul, mul_one]
    exact card_positions_eq_two (D.cycles i)
      (two_le_length_of_even (D.cycles i) (D.even i)) v hv
  · rw [ite_eq_right hv, Finset.sum_const, smul_eq_mul, mul_one]
    exact card_positions_eq_zero (D.cycles i) v hv

open Classical in
/-- The degree of a loopless vertex is twice the number of decomposition cycles through it. -/
theorem degree_eq_two_mul_card_through [G.Loopless] (D : Graph.EvenCycleDecomposition G) (v : α) :
    G.degree v = 2 * (Finset.univ.filter (fun i : Fin D.count =>
      v ∈ (D.cycles i).vertexSupport)).card := by
  have hloop : IsEmpty {e : β // G.IsLoopAt e v} :=
    ⟨fun e => Graph.not_isLoopAt G e.1 v e.2⟩
  unfold Graph.degree
  rw [Nat.card_of_isEmpty (α := {e : β // G.IsLoopAt e v}), add_zero,
    natCard_inc_eq_positions D v, natCard_positions_eq_sum D v,
    Finset.card_filter, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  split_ifs <;> simp

/-- An even cycle decomposition has no loops: a loop would lie on a cycle of length one, which is
odd. So the graph of a decomposition is loopless. -/
theorem EvenCycleDecomposition.isLoopless (D : Graph.EvenCycleDecomposition G) : G.Loopless :=
  ⟨fun _ _ hl => D.loopless hl⟩


end Graph
