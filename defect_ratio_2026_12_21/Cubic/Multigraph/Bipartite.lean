module

public import Mathlib.Combinatorics.Graph.Basic
public import Cubic.Multigraph.Cycles.Arcs
public import Cubic.Multigraph.CyclePosition
public import Cubic.Multigraph.Girth.InternalGirth
import Mathlib.Combinatorics.SimpleGraph.Coloring.Constructions

@[expose] public section

/-!
# Bipartite multigraphs

A multigraph is bipartite when its vertices carry a 2-colouring with the two ends of every edge of
different colours. A loop has equal ends, so a multigraph with a loop is not bipartite.
-/

universe u v

namespace Graph

open scoped Classical

variable {α : Type u} {β : Type v}

/-- Bipartite multigraph (D5). The vertices carry a 2-colouring with the two ends of every edge
of different colours. A loop has equal ends, so it makes the graph non-bipartite. Used for
`G - (F ∪ M)` in the quelling notions. Mathlib's `SimpleGraph.IsBipartite` is `Colorable 2` and
is not a multigraph notion; the simple case is `isBipartite_deleteEdges_ofSimpleGraph_iff`. -/
def IsBipartite (G : Graph α β) : Prop :=
  ∃ c : α → Bool, ∀ ⦃e : β⦄ ⦃x y : α⦄, G.IsLink e x y → c x ≠ c y

/-- If a walk `q` in a simple graph visits a vertex `x` among its departure vertices, it splits
there into a walk to `x` and a nonempty walk from `x`. -/
private theorem exists_split_of_mem_dropLast {V : Type*} {H : SimpleGraph V} {w y x : V}
    (q : H.Walk w y) (hx : x ∈ q.support.dropLast) :
    ∃ (s₁ : H.Walk w x) (t₁ : H.Walk x y), q.length = s₁.length + t₁.length ∧ 0 < t₁.length := by
  induction q with
  | nil => simp at hx
  | @cons a b _ h q' ih =>
    have hne : q'.support ≠ [] := SimpleGraph.Walk.support_ne_nil q'
    have hdl : (SimpleGraph.Walk.cons h q').support.dropLast = a :: q'.support.dropLast := by
      rw [SimpleGraph.Walk.support_cons]
      exact List.dropLast_cons_of_ne_nil hne
    rw [hdl, List.mem_cons] at hx
    rcases hx with rfl | hx'
    · exact ⟨.nil, .cons h q', by simp, by simp⟩
    · obtain ⟨s₁, t₁, hlen, hpos⟩ := ih hx'
      exact ⟨.cons h s₁, t₁, by simp [hlen]; omega, hpos⟩

/-- If a walk in a simple graph has a repeated departure vertex, it splits out a nonempty closed
subwalk leaving a strictly shorter walk between the original endpoints. -/
private theorem exists_split_of_not_nodup_dropLast {V : Type*} {H : SimpleGraph V} {x y : V}
    (p : H.Walk x y) (hnd : ¬ p.support.dropLast.Nodup) :
    ∃ (z : V) (s : H.Walk x z) (r : H.Walk z z) (t : H.Walk z y),
      p.length = s.length + r.length + t.length ∧ 0 < r.length ∧ 0 < s.length + t.length := by
  induction p with
  | nil => simp at hnd
  | @cons a b _ h q ih =>
    have hne : q.support ≠ [] := SimpleGraph.Walk.support_ne_nil q
    have hdl : (SimpleGraph.Walk.cons h q).support.dropLast = a :: q.support.dropLast := by
      rw [SimpleGraph.Walk.support_cons]
      exact List.dropLast_cons_of_ne_nil hne
    rw [hdl, List.nodup_cons] at hnd
    by_cases ha : a ∈ q.support.dropLast
    · obtain ⟨s₁, t₁, hlen, hpos⟩ := exists_split_of_mem_dropLast q ha
      exact ⟨a, .nil, .cons h s₁, t₁, by simp [hlen]; omega, by simp, by omega⟩
    · have hndq : ¬ q.support.dropLast.Nodup := fun hq => hnd ⟨ha, hq⟩
      obtain ⟨z, s', r, t, hlen, hr, hst⟩ := ih hndq
      exact ⟨z, .cons h s', r, t, by simp [hlen]; omega, hr, by simp⟩

/-- Every odd closed walk in a simple graph yields an odd closed walk with no repeated departure
vertices. -/
private theorem exists_odd_closed_dropLast_nodup {V : Type*} {H : SimpleGraph V} :
    ∀ (n : ℕ) {x : V} (p : H.Walk x x), p.length = n → Odd p.length →
      ∃ (v : V) (c : H.Walk v v), Odd c.length ∧ c.support.dropLast.Nodup := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro x p hlen hodd
    by_cases hnd : p.support.dropLast.Nodup
    · exact ⟨x, p, hodd, hnd⟩
    · obtain ⟨z, s, r, t, hplen, hrpos, hstpos⟩ := exists_split_of_not_nodup_dropLast p hnd
      have hp_sum : p.length = r.length + (s.append t).length := by
        rw [SimpleGraph.Walk.length_append]
        omega
      have hpar : Odd r.length ∨ Odd (s.append t).length := by
        by_cases hr : Odd r.length
        · exact Or.inl hr
        · right
          have hev : Even r.length := Nat.not_odd_iff_even.1 hr
          rw [hp_sum, add_comm, Nat.odd_add] at hodd
          exact hodd.mpr hev
      rcases hpar with hrodd | hstodd
      · have hrlt : r.length < n := by
          rw [← hlen, hp_sum, SimpleGraph.Walk.length_append]
          omega
        exact ih r.length hrlt r rfl hrodd
      · have hstlt : (s.append t).length < n := by
          rw [← hlen, hp_sum]
          omega
        exact ih (s.append t).length hstlt (s.append t) rfl hstodd

private theorem ofSimpleGraphWalk_length {x y : V(G)} (p : G.toSimpleGraph.Walk x y) :
    (Walk.ofSimpleGraphWalk (G := G) p).length = p.length := by
  induction p with
  | nil => rfl
  | cons _ _ ih => simp [Walk.ofSimpleGraphWalk, ih]

private theorem ofSimpleGraphWalk_tails {x y : V(G)} (p : G.toSimpleGraph.Walk x y) :
    (Walk.ofSimpleGraphWalk (G := G) p).tails = p.support.dropLast.map Subtype.val := by
  induction p with
  | nil => simp [Walk.ofSimpleGraphWalk, Walk.tails]
  | @cons a b _ h q ih =>
    have hne : q.support ≠ [] := SimpleGraph.Walk.support_ne_nil q
    rw [SimpleGraph.Walk.support_cons, List.dropLast_cons_of_ne_nil hne, List.map_cons]
    simp [Walk.ofSimpleGraphWalk, Walk.tails, ih]

private theorem edges_nodup_of_closed_tails_nodup {a : α} (w : Walk (G := G) a a)
    (hpos : 0 < w.length) (ht : w.tails.Nodup) (h2 : w.length ≠ 2) : w.IsTrail := by
  change w.edges.Nodup
  rw [List.Nodup, List.pairwise_iff_getElem]
  intro i j hi hj hij heq
  have hlen_e : w.edges.length = w.length := Graph.length_edges' w
  have hlen_t : w.tails.length = w.length := Graph.length_tails w
  have hi_len : i < w.length := hlen_e ▸ hi
  have hj_len : j < w.length := hlen_e ▸ hj
  have hgi : w.edges[i]? = some w.edges[i] := List.getElem?_eq_getElem hi
  have hgj : w.edges[j]? = some w.edges[j] := List.getElem?_eq_getElem hj
  rw [heq] at hgi
  obtain ⟨ai, bi, hai, hbi, hli⟩ := w.edges_getElem?_ends i w.edges[j] hgi
  obtain ⟨aj, bj, haj, hbj, hlj⟩ := w.edges_getElem?_ends j w.edges[j] hgj
  have h_tails_inj : ∀ {p q : ℕ} {v : α}, w.tails[p]? = some v → w.tails[q]? = some v → p = q := by
    intro p q v hp hq
    rw [List.getElem?_eq_some_iff] at hp hq
    obtain ⟨hp', hp⟩ := hp
    obtain ⟨hq', hq⟩ := hq
    exact (ht.getElem_inj_iff).mp (hp.trans hq.symm)
  have hhead : w.tails[0]? = some a := Graph.tails_getElem?_zero w hpos
  rcases hli.eq_and_eq_or_eq_and_eq hlj with ⟨ha_eq, hb_eq⟩ | ⟨hab_eq, hba_eq⟩
  · have : i = j := h_tails_inj hai (ha_eq ▸ haj)
    omega
  · by_cases hj1 : j + 1 < w.length
    · have hbj' : w.tails[j + 1]? = some bj := by
        rwa [List.getElem?_append_left (by rw [hlen_t]; exact hj1)] at hbj
      have : i = j + 1 := h_tails_inj hai (hab_eq ▸ hbj')
      omega
    · have hj_last : j + 1 = w.length := by omega
      have hbj_a : bj = a := by
        rw [List.getElem?_append_right (by rw [hlen_t]; omega), hlen_t] at hbj
        have hidx : j + 1 - w.length = 0 := by omega
        rw [hidx] at hbj
        simp only [List.getElem?_cons_zero, Option.some.injEq] at hbj
        exact hbj.symm
      have hi0 : i = 0 := h_tails_inj hai (hab_eq ▸ hbj_a ▸ hhead)
      have hbi_a1 : w.tails[i + 1]? = some bi := by
        rwa [List.getElem?_append_left (by rw [hlen_t]; omega)] at hbi
      have hj1' : i + 1 = j := h_tails_inj hbi_a1 (hba_eq ▸ haj)
      omega

/-- Q01 [LIB]. A multigraph is bipartite iff it has no odd elementary cycle. Mathlib-free
converse of `Graph.Walk.Cycle` parity (`Cycle.even_length_of_bipartite`, Cycles/Arcs.lean). -/
theorem isBipartite_iff_forall_cycle_even (G : Graph α β) :
    G.IsBipartite ↔ ∀ C : Graph.Walk.Cycle (G := G), Even C.walk.length := by
  constructor
  · rintro ⟨c, hc⟩ C
    exact Graph.Cycle.even_length_of_bipartite (fun e x y h => hc h) C
  · intro heven
    have hnl : ∀ e x, ¬ G.IsLink e x x := fun e x hl => by
      have hc := heven (Graph.loopCycle hl)
      simp [Graph.loopCycle, Graph.Walk.length] at hc
    have hcol2 : G.toSimpleGraph.Colorable 2 := by
      rw [SimpleGraph.two_colorable_iff_forall_loop_even]
      intro u p
      by_contra hnot
      have hodd : Odd p.length := Nat.not_even_iff_odd.1 hnot
      obtain ⟨v, c, hc_odd, hc_nd⟩ := exists_odd_closed_dropLast_nodup p.length p rfl hodd
      let w : G.Walk v.1 v.1 := Walk.ofSimpleGraphWalk c
      have hw_len : w.length = c.length := ofSimpleGraphWalk_length c
      have hw_odd : Odd w.length := hw_len ▸ hc_odd
      have hw_pos : 0 < w.length := Nat.pos_of_ne_zero (fun h => by simp [h] at hw_odd)
      have hw_ne2 : w.length ≠ 2 := fun h => by rw [h] at hw_odd; exact absurd hw_odd (by decide)
      have hw_tails : w.tails.Nodup := by
        rw [ofSimpleGraphWalk_tails]
        exact List.Nodup.map Subtype.val_injective hc_nd
      have hw_trail : w.IsTrail := edges_nodup_of_closed_tails_nodup w hw_pos hw_tails hw_ne2
      let C : Graph.Walk.Cycle (G := G) :=
        { base := v.1, walk := w, nonempty := hw_pos, trail := hw_trail, simple := hw_tails }
      exact (Nat.not_even_iff_odd.2 hw_odd) (heven C)
    obtain ⟨col⟩ := hcol2
    refine ⟨fun x => if hx : x ∈ V(G) then decide (col ⟨x, hx⟩ = 0) else false, ?_⟩
    intro e x y hl
    have hne : x ≠ y := fun hxy => hnl e x (hxy ▸ hl)
    have hadj : G.toSimpleGraph.Adj ⟨x, hl.left_mem⟩ ⟨y, hl.right_mem⟩ :=
      ⟨fun h => hne (congrArg Subtype.val h), ⟨e, hl⟩⟩
    have hcol_ne := col.valid hadj
    have hx2 : col ⟨x, hl.left_mem⟩ = 0 ∨ col ⟨x, hl.left_mem⟩ = 1 := by omega
    have hy2 : col ⟨y, hl.right_mem⟩ = 0 ∨ col ⟨y, hl.right_mem⟩ = 1 := by omega
    dsimp only
    split_ifs with hxmem hymem
    · rcases hx2 with hx0 | hx1 <;> rcases hy2 with hy0 | hy1
      · exact absurd (hx0.trans hy0.symm) hcol_ne
      · simp [hx0, hy1]
      · simp [hx1, hy0]
      · exact absurd (hx1.trans hy1.symm) hcol_ne
    · exact absurd hl.right_mem hymem
    · exact absurd hl.left_mem hxmem
    · exact absurd hl.left_mem hxmem

private def walkLiftDeleteEdges (G : Graph α β) (X M : Set β) :
    ∀ {x y : α} (p : (G.deleteEdges X).Walk x y), (∀ e ∈ p.edges, e ∉ M) →
      (G.deleteEdges (X ∪ M)).Walk x y
  | _, _, .nil x, _ => .nil x
  | _, _, .cons e h q, hM =>
    have heM : e ∉ M := hM e (by simp [Walk.edges])
    have heX : G.IsLink e _ _ ∧ e ∉ X := by rwa [← deleteEdges_isLink]
    have hXM : (G.deleteEdges (X ∪ M)).IsLink e _ _ := by
      rw [deleteEdges_isLink]
      exact ⟨heX.1, fun hmem => hmem.elim heX.2 heM⟩
    .cons e hXM (walkLiftDeleteEdges G X M q (fun f hf => hM f (by simp [Walk.edges, hf])))

private theorem walkLiftDeleteEdges_length (G : Graph α β) (X M : Set β) {x y : α}
    (p : (G.deleteEdges X).Walk x y) (hM : ∀ e ∈ p.edges, e ∉ M) :
    (walkLiftDeleteEdges G X M p hM).length = p.length := by
  induction p with
  | nil => rfl
  | cons _ _ _ ih => simp [walkLiftDeleteEdges, Walk.length, ih]

private theorem walkLiftDeleteEdges_edges (G : Graph α β) (X M : Set β) {x y : α}
    (p : (G.deleteEdges X).Walk x y) (hM : ∀ e ∈ p.edges, e ∉ M) :
    (walkLiftDeleteEdges G X M p hM).edges = p.edges := by
  induction p with
  | nil => rfl
  | cons _ _ _ ih => simp [walkLiftDeleteEdges, Walk.edges, ih]

private theorem walkLiftDeleteEdges_tails (G : Graph α β) (X M : Set β) {x y : α}
    (p : (G.deleteEdges X).Walk x y) (hM : ∀ e ∈ p.edges, e ∉ M) :
    (walkLiftDeleteEdges G X M p hM).tails = p.tails := by
  induction p with
  | nil => rfl
  | cons _ _ _ ih => simp [walkLiftDeleteEdges, Walk.tails, ih]

/-- Q02 [LIB] (criterion L0). For edge sets `X` and `M`: `G - (X ∪ M)` is bipartite iff every
odd elementary cycle of `G - X` contains an edge of `M`. Applied with `M` a perfect matching. -/
theorem isBipartite_deleteEdges_union_iff (G : Graph α β) (X M : Set β) :
    (G.deleteEdges (X ∪ M)).IsBipartite ↔
      ∀ C : Graph.Walk.Cycle (G := G.deleteEdges X), Odd C.walk.length →
        ∃ e ∈ C.edgeSupport, e ∈ M := by
  rw [isBipartite_iff_forall_cycle_even]
  constructor
  · intro heven C hodd
    by_contra hnone
    push Not at hnone
    have hM : ∀ e ∈ C.walk.edges, e ∉ M := fun e he => hnone e he
    let w' := walkLiftDeleteEdges G X M C.walk hM
    let C' : Graph.Walk.Cycle (G := G.deleteEdges (X ∪ M)) :=
      { base := C.base
        walk := w'
        nonempty := by rw [walkLiftDeleteEdges_length]; exact C.nonempty
        trail := by change w'.edges.Nodup; rw [walkLiftDeleteEdges_edges]; exact C.trail
        simple := by rw [walkLiftDeleteEdges_tails]; exact C.simple }
    have hlen : Odd C'.walk.length := by
      show Odd w'.length
      rw [walkLiftDeleteEdges_length]
      exact hodd
    exact (Nat.not_even_iff_odd.2 hlen) (heven C')
  · intro hhit C'
    by_contra hnot
    have hodd : Odd C'.walk.length := Nat.not_even_iff_odd.1 hnot
    have hle : G.deleteEdges (X ∪ M) ≤ G.deleteEdges X :=
      ⟨fun _ hx => hx, fun e x y h => by
        rw [deleteEdges_isLink] at h ⊢
        exact ⟨h.1, fun hx => h.2 (Or.inl hx)⟩⟩
    let C : Graph.Walk.Cycle (G := G.deleteEdges X) := Walk.Cycle.ofLE hle C'
    have hCodd : Odd C.walk.length := by
      simpa [C, Walk.Cycle.ofLE, Walk.length_ofLE] using hodd
    obtain ⟨e, heC, heM⟩ := hhit C hCodd
    have heC' : e ∈ C'.walk.edges := by
      simpa [C, Walk.Cycle.ofLE, Walk.Cycle.edgeSupport, Walk.edgeSupport, Walk.edges_ofLE] using heC
    obtain ⟨a, b, hl⟩ := exists_isLink_mem_vertices_of_mem_edges C'.walk heC'
    have he_mem := hl.1
    rw [deleteEdges_isLink] at he_mem
    exact he_mem.2 (Or.inr heM)

end Graph
