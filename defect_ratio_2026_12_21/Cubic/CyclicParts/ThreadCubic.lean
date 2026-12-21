module
public import Cubic.CyclicParts.ThreadMultigraph
public import Cubic.Multigraph.Degree
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.SetTheory.Cardinal.Finite

@[expose] public section

/-!
# Cubicity of the thread multigraph

Leaf module for task S1 (see `ThreadMultigraph`). Setting: `G` finite simple, `P` finite with
every vertex of `P` of degree `2` or `3` in `G[P]`, branch set `B = branchSet G P`.

For `b ∈ B` let `N b = innerNbrs G P b`. Every `y ∈ N b` gives a P-edge `s(b, y)`, which lies on
exactly one thread. A thread with ends `u, v` contains `b` only at its ends, so it carries
`[u = b] + [v = b]` P-edges at `b`. Double counting over threads gives `innerDeg G P b = 3` P-edges
in total, which is the library degree `(threadGraph G P).degree b`.

Main results:
* `threadGraph_degree_branch`: `(threadGraph G P).degree b = 3` for `b ∈ branchSet G P`.

Walk lemmas: `mem_ends_of_interior` (branch vertices on a thread are its ends), `atEdges_of_start`,
`atEdges_of_loop`, `card_atEdges` (count of P-edges at `b` on a single walk).
Thread lemmas: `support_pair_of_edge` (a thread through an edge with both ends in `B` is that
edge), `threadMk_eq_of_edge` (a P-edge at `b` lies on at most one thread).
-/

namespace SimpleGraph

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

noncomputable instance fintypeThread (P : Finset V) : Fintype (Thread G P) :=
  Fintype.ofFinite _

omit [Fintype V] [DecidableEq V] [DecidableRel G.Adj] in
theorem mem_ends_of_interior (B : Finset V) {a c : V} (p : G.Walk a c) (hI : Interior G B p) :
    ∀ z ∈ p.support, z ∈ B → z = a ∨ z = c := by
  induction p with
  | nil =>
    intro z hz _
    simp only [Walk.support_nil, List.mem_singleton] at hz
    exact Or.inl hz
  | @cons u y w h q ih =>
    obtain ⟨hy, hq⟩ := hI
    intro z hz hzB
    rw [Walk.support_cons, List.mem_cons] at hz
    rcases hz with hz | hz
    · exact Or.inl hz
    · rcases ih hq z hz hzB with hzy | hzw
      · by_cases hl : 0 < q.length
        · rw [hzy] at hzB
          exact absurd hzB (hy hl)
        · have hl0 : q.length = 0 := by omega
          exact Or.inr (by rw [hzy]; exact Walk.eq_of_length_eq_zero hl0)
      · exact Or.inr hzw

omit [Fintype V] [DecidableEq V] [DecidableRel G.Adj] in
theorem exists_concat_of_ne {a c : V} (q : G.Walk a c) (hne : a ≠ c) :
    ∃ (w : V) (r : G.Walk a w) (h : G.Adj w c), q = r.concat h := by
  obtain ⟨w, h2, r2, hq⟩ : ∃ (w : V) (h2 : G.Adj c w) (r2 : G.Walk w a),
      q.reverse = Walk.cons h2 r2 := by
    cases hr : q.reverse with
    | nil => exact absurd rfl hne
    | cons h2 r2 => exact ⟨_, h2, r2, rfl⟩
  refine ⟨w, r2.reverse, h2.symm, ?_⟩
  have := congrArg Walk.reverse hq
  rw [Walk.reverse_reverse, Walk.reverse_cons] at this
  rw [Walk.concat_eq_append]
  exact this

/-- The `P`-neighbours `y` of `b` such that the edge `s(b, y)` lies on the walk `p`. -/
def atEdges (P : Finset V) (b : V) {u v : V} (p : G.Walk u v) : Finset V :=
  (innerNbrs G P b).filter fun y => s(b, y) ∈ p.edges

theorem atEdges_reverse (P : Finset V) (b : V) {u v : V} (p : G.Walk u v) :
    atEdges G P b p.reverse = atEdges G P b p := by
  simp only [atEdges, Walk.edges_reverse, List.mem_reverse]

/-- A walk from a branch vertex `b` with other end `v ≠ b`, interior outside `B`, has exactly
one P-edge at `b`. -/
theorem atEdges_of_start {P : Finset V} {b v : V} (p : G.Walk b v) (hpos : 0 < p.length)
    (hI : Interior G (branchSet G P) p) (hP : ∀ x ∈ p.support, x ∈ P) (hvb : v ≠ b)
    (hbB : b ∈ branchSet G P) :
    ∃ x, G.Adj b x ∧ atEdges G P b p = {x} := by
  cases p with
  | nil => simp at hpos
  | @cons _ x _ h q =>
    obtain ⟨hx, hq⟩ := hI
    refine ⟨x, h, ?_⟩
    ext y
    constructor
    · intro hy
      simp only [atEdges, Finset.mem_filter, mem_innerNbrs, Walk.edges_cons,
        List.mem_cons] at hy
      obtain ⟨_, hmem | hmem⟩ := hy
      · simp only [Finset.mem_singleton]
        exact Sym2.congr_right.mp hmem
      · exfalso
        have hbq := q.fst_mem_support_of_mem_edges hmem
        rcases mem_ends_of_interior G _ q hq b hbq hbB with h1 | h1
        · exact G.ne_of_adj h h1
        · exact hvb h1.symm
    · intro hy
      rw [Finset.mem_singleton] at hy
      subst hy
      unfold atEdges
      exact Finset.mem_filter.2 ⟨(mem_innerNbrs G).2 ⟨h, hP _ (List.mem_cons_of_mem _ (Walk.start_mem_support q))⟩, by simp⟩

/-- A closed walk from a branch vertex `b` (with positive length, trail, interior outside `B`)
has exactly two P-edges at `b`: its first and its last edge. -/
theorem atEdges_of_loop {P : Finset V} {b : V} (p : G.Walk b b) (hpos : 0 < p.length)
    (ht : p.IsTrail) (hI : Interior G (branchSet G P) p) (hP : ∀ x ∈ p.support, x ∈ P)
    (hbB : b ∈ branchSet G P) :
    ∃ x w : V, x ≠ w ∧ atEdges G P b p = {x, w} := by
  cases p with
  | nil => simp at hpos
  | @cons _ x _ h q =>
    obtain ⟨w, r, h', rfl⟩ := exists_concat_of_ne G q (G.ne_of_adj h).symm
    have hI' := (interior_cons_iff G _ h _).1 hI
    have hr : Interior G (branchSet G P) r := ((interior_concat G _ r h').1 hI'.2).1
    have hnod := ht.edges_nodup
    rw [Walk.edges_cons, List.nodup_cons] at hnod
    have hwmem : s(w, b) ∈ (r.concat h').edges := by
      rw [Walk.edges_concat, List.concat_eq_append]
      simp
    have hxw : x ≠ w := by
      intro hxw
      subst hxw
      exact hnod.1 (by rw [Sym2.eq_swap]; exact hwmem)
    have hmem : ∀ y, s(b, y) ∈ (Walk.cons h (r.concat h')).edges ↔ y = x ∨ y = w := by
      intro y
      simp only [Walk.edges_cons, Walk.edges_concat, List.concat_eq_append, List.mem_cons,
        List.mem_append, List.not_mem_nil, or_false]
      constructor
      · rintro (h1 | h1 | h1)
        · exact Or.inl (Sym2.congr_right.mp h1)
        · exfalso
          have hbr := r.fst_mem_support_of_mem_edges h1
          rcases mem_ends_of_interior G _ r hr b hbr hbB with e | e
          · exact G.ne_of_adj h e
          · exact G.ne_of_adj h' e.symm
        · exact Or.inr (Sym2.congr_right.mp (h1.trans Sym2.eq_swap))
      · rintro (rfl | rfl)
        · exact Or.inl rfl
        · exact Or.inr (Or.inr Sym2.eq_swap)
    have hxP : x ∈ P := hP x (Walk.snd_mem_support_of_mem_edges _ ((hmem x).2 (Or.inl rfl)))
    have hwP : w ∈ P := hP w (Walk.snd_mem_support_of_mem_edges _ ((hmem w).2 (Or.inr rfl)))
    refine ⟨x, w, hxw, ?_⟩
    ext y
    simp only [atEdges, Finset.mem_filter, mem_innerNbrs, Finset.mem_insert,
      Finset.mem_singleton]
    constructor
    · rintro ⟨_, hy⟩
      exact (hmem y).1 hy
    · intro hy
      refine ⟨⟨?_, ?_⟩, (hmem y).2 hy⟩
      · rcases hy with rfl | rfl
        · exact h
        · exact h'.symm
      · rcases hy with rfl | rfl
        · exact hxP
        · exact hwP

/-- The P-edge count of a single thread-shaped walk at a branch vertex `b`: `[u = b] + [v = b]`. -/
theorem card_atEdges {P : Finset V} {b u v : V} (p : G.Walk u v) (hpos : 0 < p.length)
    (ht : p.IsTrail) (hI : Interior G (branchSet G P) p) (hP : ∀ x ∈ p.support, x ∈ P)
    (hbB : b ∈ branchSet G P) :
    (atEdges G P b p).card = (if u = b then 1 else 0) + (if v = b then 1 else 0) := by
  by_cases hu : u = b
  · subst u
    by_cases hv : v = b
    · subst v
      obtain ⟨x, w, hxw, he⟩ := atEdges_of_loop G p hpos ht hI hP hbB
      rw [he, Finset.card_pair hxw]
      simp
    · obtain ⟨x, _, he⟩ := atEdges_of_start G p hpos hI hP hv hbB
      rw [he]
      simp [hv]
  · by_cases hv : v = b
    · subst v
      have hpos' : 0 < p.reverse.length := by simpa using hpos
      have hI' := (interior_reverse G _ p).2 hI
      have hP' : ∀ x ∈ p.reverse.support, x ∈ P := fun z hz => hP z (by simpa using hz)
      obtain ⟨x, _, he⟩ := atEdges_of_start G p.reverse hpos' hI' hP' hu hbB
      rw [← atEdges_reverse G P b p, he]
      simp [hu]
    · have hempty : atEdges G P b p = ∅ := by
        unfold atEdges
        rw [Finset.filter_eq_empty_iff]
        intro y _ hy
        rcases mem_ends_of_interior G _ p hI b (p.fst_mem_support_of_mem_edges hy) hbB with h | h
        · exact hu h.symm
        · exact hv h.symm
      rw [hempty]
      simp [hu, hv]

/-- The thread-level P-edge count at `b`: the number of P-edges at `b` on the class of `t`.
The value is independent of the orientation, since reversal preserves the edge set. -/
def threadEnds (P : Finset V) (b : V) (t : Thread G P) : Finset V :=
  Quotient.lift (fun a : ThreadWalk G P => atEdges G P b a.2.2.1) (by
    intro a c h
    rcases h with h | h
    · rw [h]
    · rw [h]
      exact (atEdges_reverse G P b _).symm) t

theorem threadEnds_threadMk {P : Finset V} (b : V) (a : ThreadWalk G P) :
    threadEnds G P b (threadMk G a) = atEdges G P b a.2.2.1 :=
  rfl

/-- Two thread walks with the same class have the same ends, in some order. -/
theorem ends_of_threadMk_eq {P : Finset V} {a c : ThreadWalk G P}
    (h : threadMk G a = threadMk G c) :
    (c.1 = a.1 ∧ c.2.1 = a.2.1) ∨ (c.1 = a.2.1 ∧ c.2.1 = a.1) := by
  obtain h1 | h1 : c = a ∨ c = revT G a := Quotient.exact h
  · subst h1
    exact Or.inl ⟨rfl, rfl⟩
  · rw [h1]
    exact Or.inr ⟨rfl, rfl⟩

theorem isLinkT_threadMk {P : Finset V} (a : ThreadWalk G P) (x y : V) :
    IsLinkT G P (threadMk G a) x y ↔ (a.1 = x ∧ a.2.1 = y) ∨ (a.1 = y ∧ a.2.1 = x) := by
  constructor
  · rintro ⟨c, hc, hxy⟩
    rcases ends_of_threadMk_eq G hc with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
      rcases hxy with ⟨e1, e2⟩ | ⟨e1, e2⟩
    · exact Or.inl ⟨by rw [h1, e1], by rw [h2, e2]⟩
    · exact Or.inr ⟨by rw [h1, e1], by rw [h2, e2]⟩
    · exact Or.inr ⟨by rw [h1, e2], by rw [h2, e1]⟩
    · exact Or.inl ⟨by rw [h1, e2], by rw [h2, e1]⟩
  · rintro (h | h)
    · exact ⟨a, rfl, Or.inl h⟩
    · exact ⟨a, rfl, Or.inr h⟩

theorem inc_threadMk {P : Finset V} (a : ThreadWalk G P) (b : V) :
    (threadGraph G P).Inc (threadMk G a) b ↔ a.1 = b ∨ a.2.1 = b := by
  unfold Graph.Inc
  constructor
  · rintro ⟨y, hy⟩
    rw [threadGraph_isLink_iff, isLinkT_threadMk] at hy
    rcases hy with ⟨h1, _⟩ | ⟨_, h2⟩
    · exact Or.inl h1
    · exact Or.inr h2
  · rintro (h | h)
    · exact ⟨a.2.1, by rw [threadGraph_isLink_iff, isLinkT_threadMk]; exact Or.inl ⟨h, rfl⟩⟩
    · exact ⟨a.1, by rw [threadGraph_isLink_iff, isLinkT_threadMk]; exact Or.inr ⟨rfl, h⟩⟩

theorem isLoopAt_threadMk {P : Finset V} (a : ThreadWalk G P) (b : V) :
    (threadGraph G P).IsLoopAt (threadMk G a) b ↔ a.1 = b ∧ a.2.1 = b := by
  rw [Graph.IsLoopAt, threadGraph_isLink_iff, isLinkT_threadMk]
  constructor
  · rintro (h | h) <;> exact h
  · intro h
    exact Or.inl h

open scoped Classical in
/-- The per-thread identity: indicator of `Inc` plus indicator of `IsLoopAt` equals the number
of P-edges at `b` on the thread. -/
theorem card_threadEnds {P : Finset V} {b : V} (hbB : b ∈ branchSet G P) (a : ThreadWalk G P) :
    (threadEnds G P b (threadMk G a)).card =
      (if (threadGraph G P).Inc (threadMk G a) b then 1 else 0) +
        (if (threadGraph G P).IsLoopAt (threadMk G a) b then 1 else 0) := by
  obtain ⟨u, v, p, hp⟩ := a
  rw [threadEnds_threadMk, card_atEdges G p hp.pos hp.trail hp.interior hp.inP hbB]
  simp only [inc_threadMk, isLoopAt_threadMk]
  by_cases h1 : u = b <;> by_cases h2 : v = b <;> simp [h1, h2]

/-- A thread through an edge `s(b, y)` with both ends in `B` has the two ends `b` and `y`: its
support is `[b, y]` or `[y, b]`. -/
theorem support_pair_of_edge {P : Finset V} {b y u v : V} {q : G.Walk u v}
    (hq : IsThread G P q) (hby : G.Adj b y) (hbB : b ∈ branchSet G P)
    (hyB : y ∈ branchSet G P) (he : s(b, y) ∈ q.edges) :
    q.support = [b, y] ∨ q.support = [y, b] := by
  cases q with
  | nil => exact absurd hq.pos (by simp)
  | @cons _ x _ h r =>
    have hI := (interior_cons_iff G _ h r).1 hq.interior
    obtain ⟨hx, hr⟩ := hI
    have hr0 : r.length = 0 := by
      by_contra hne
      have hpos : 0 < r.length := Nat.pos_of_ne_zero hne
      have hxB := hx hpos
      rw [Walk.edges_cons, List.mem_cons] at he
      rcases he with he | he
      · have hxmem : x ∈ s(b, y) := by rw [he]; simp
        rcases Sym2.mem_iff.1 hxmem with e | e
        · exact hxB (by rw [e]; exact hbB)
        · exact hxB (by rw [e]; exact hyB)
      · have hbr := r.fst_mem_support_of_mem_edges he
        have hyr := r.snd_mem_support_of_mem_edges he
        rcases mem_ends_of_interior G _ r hr b hbr hbB with e1 | e1
        · exact hxB (by rw [← e1]; exact hbB)
        · rcases mem_ends_of_interior G _ r hr y hyr hyB with e2 | e2
          · exact hxB (by rw [← e2]; exact hyB)
          · exact G.ne_of_adj hby (e1.trans e2.symm)
    cases r with
    | nil =>
      rw [Walk.edges_cons, Walk.edges_nil, List.mem_singleton] at he
      rcases Sym2.eq_iff.mp he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact Or.inl rfl
      · exact Or.inr rfl
    | cons _ _ => simp at hr0

/-- A P-edge `s(b, y)` lies on at most one thread: two threads through it are equal as classes. -/
theorem threadMk_eq_of_edge {P : Finset V}
    (hP : ∀ v ∈ P, 2 ≤ innerDeg G P v ∧ innerDeg G P v ≤ 3)
    {b y : V} (hbB : b ∈ branchSet G P) (hby : G.Adj b y) (a c : ThreadWalk G P)
    (ha : s(b, y) ∈ a.2.2.1.edges) (hc : s(b, y) ∈ c.2.2.1.edges) :
    threadMk G a = threadMk G c := by
  obtain ⟨u, v, p, hp⟩ := a
  obtain ⟨u', v', q, hq⟩ := c
  have hyA : y ∈ p.support := p.snd_mem_support_of_mem_edges ha
  have hyC : y ∈ q.support := q.snd_mem_support_of_mem_edges hc
  by_cases hyB : y ∈ branchSet G P
  · have hs : p.support = q.support ∨ p.support = q.reverse.support := by
      rcases support_pair_of_edge G hp hby hbB hyB ha with h1 | h1 <;>
        rcases support_pair_of_edge G hq hby hbB hyB hc with h2 | h2 <;>
        simp [Walk.support_reverse, h1, h2]
    rcases hs with h | h
    · exact congrArg (threadMk G) (threadWalk_eq_of_support_eq G hp hq h)
    · have e : (⟨u, v, ⟨p, hp⟩⟩ : ThreadWalk G P) = revT G ⟨u', v', ⟨q, hq⟩⟩ :=
        threadWalk_eq_of_support_eq G hp (IsThread.reverse G hq) h
      rw [congrArg (threadMk G) e]
      exact Quotient.sound (Or.inr (revT_revT G _).symm)
  · have hs : p.support = q.support ∨ p.support = q.reverse.support :=
      support_eq_or_reverse_of_mem G hP hp hq hyA hyC hyB
    rcases hs with h | h
    · exact congrArg (threadMk G) (threadWalk_eq_of_support_eq G hp hq h)
    · have e : (⟨u, v, ⟨p, hp⟩⟩ : ThreadWalk G P) = revT G ⟨u', v', ⟨q, hq⟩⟩ :=
        threadWalk_eq_of_support_eq G hp (IsThread.reverse G hq) h
      rw [congrArg (threadMk G) e]
      exact Quotient.sound (Or.inr (revT_revT G _).symm)

/-- Each P-edge `s(b, y)` at a branch vertex lies on exactly one thread. -/
theorem sum_threadEnds_eq_one {P : Finset V}
    (hP : ∀ v ∈ P, 2 ≤ innerDeg G P v ∧ innerDeg G P v ≤ 3)
    {b y : V} (hbB : b ∈ branchSet G P) (hby : G.Adj b y) (hyP : y ∈ P) :
    ∑ t : Thread G P, (if y ∈ threadEnds G P b t then 1 else 0) = 1 := by
  classical
  obtain ⟨u, v, q, hq, he⟩ := exists_thread_through_edge G hP hbB hby hyP
  simp only [Finset.sum_boole, Nat.cast_id]
  rw [Finset.card_eq_one]
  refine ⟨threadMk G ⟨u, v, q, hq⟩, ?_⟩
  ext t
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
  constructor
  · obtain ⟨c, rfl⟩ : ∃ c, threadMk G c = t := Quotient.exists_rep t
    intro hy
    rw [threadEnds_threadMk, atEdges, Finset.mem_filter] at hy
    exact threadMk_eq_of_edge G hP hbB hby c ⟨u, v, q, hq⟩ hy.2 he
  · rintro rfl
    rw [threadEnds_threadMk, atEdges, Finset.mem_filter]
    exact ⟨(mem_innerNbrs G).2 ⟨hby, hyP⟩, he⟩

/-- Summing P-edge counts over threads gives `innerDeg G P b`. -/
theorem sum_threadEnds_card {P : Finset V}
    (hP : ∀ v ∈ P, 2 ≤ innerDeg G P v ∧ innerDeg G P v ≤ 3)
    {b : V} (hbB : b ∈ branchSet G P) :
    ∑ t : Thread G P, (threadEnds G P b t).card = innerDeg G P b := by
  classical
  have hsub : ∀ t : Thread G P, threadEnds G P b t ⊆ innerNbrs G P b := by
    intro t
    refine Quotient.inductionOn t ?_
    intro c
    exact Finset.filter_subset _ _
  calc ∑ t : Thread G P, (threadEnds G P b t).card
      = ∑ t : Thread G P, ∑ y ∈ innerNbrs G P b,
          (if y ∈ threadEnds G P b t then 1 else 0) := by
        refine Finset.sum_congr rfl fun t _ => ?_
        simp only [Finset.sum_boole, Nat.cast_id]
        rw [Finset.filter_mem_eq_inter, Finset.inter_eq_right.2 (hsub t)]
    _ = ∑ y ∈ innerNbrs G P b, ∑ t : Thread G P,
          (if y ∈ threadEnds G P b t then 1 else 0) := Finset.sum_comm
    _ = ∑ y ∈ innerNbrs G P b, 1 := by
        refine Finset.sum_congr rfl fun y hy => ?_
        obtain ⟨hadj, hyP⟩ := (mem_innerNbrs G).1 hy
        exact sum_threadEnds_eq_one G hP hbB hadj hyP
    _ = innerDeg G P b := by simp [innerDeg]

omit [Fintype V] [DecidableEq V] [DecidableRel G.Adj] in
theorem card_subtype_eq_sum' {α : Type*} [Fintype α] (p : α → Prop) [DecidablePred p] :
    Nat.card {x // p x} = ∑ x, if p x then 1 else 0 := by
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype, Finset.card_filter]

/-- Cubicity of the thread multigraph: every branch vertex has degree `3`. -/
theorem threadGraph_degree_branch {P : Finset V}
    (hP : ∀ v ∈ P, 2 ≤ innerDeg G P v ∧ innerDeg G P v ≤ 3) {b : V}
    (hbB : b ∈ branchSet G P) :
    (threadGraph G P).degree b = 3 := by
  classical
  have hdeg : innerDeg G P b = 3 := (Finset.mem_filter.1 hbB).2
  unfold Graph.degree
  rw [card_subtype_eq_sum', card_subtype_eq_sum', ← Finset.sum_add_distrib]
  have hterm : ∀ t : Thread G P,
      ((if (threadGraph G P).Inc t b then 1 else 0) +
        (if (threadGraph G P).IsLoopAt t b then 1 else 0) : ℕ) =
        (threadEnds G P b t).card := by
    intro t
    obtain ⟨a, rfl⟩ : ∃ a, threadMk G a = t := Quotient.exists_rep t
    exact (card_threadEnds G hbB a).symm
  rw [Finset.sum_congr rfl (fun t _ => hterm t), sum_threadEnds_card G hP hbB, hdeg]

end SimpleGraph
