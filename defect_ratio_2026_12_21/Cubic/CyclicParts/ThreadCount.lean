module
public import Cubic.CyclicParts.ThreadGraph
public import Mathlib.Algebra.Group.Even
public import Mathlib.Combinatorics.SimpleGraph.Trails
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Sym.Sym2

@[expose] public section

/-!
# Existence of threads through a branch edge

Leaf module for task S1 (threads of a degree-bounded induced subgraph, see `ThreadGraph`).
Setting: `G` finite simple, `P` finite with every vertex of `P` of degree `2` or `3` in `G[P]`,
branch set `B = branchSet G P`.

Main result, `SimpleGraph.exists_thread_through_edge`: for `b ∈ B` and a neighbour `y ∈ P` of `b`,
some thread `q` of `P` uses the edge `s(b, y)`.

Proof. Walks are grown at their start by a new vertex. A trail `p` from `z` to a branch vertex `b`
with interior outside `B` and `z ∉ B` has exactly two neighbours of `z` in `P`. The trail uses an
odd number of edges at `z` (its ends are `z ≠ b`), hence at most one of the two edges at `z`
(at most two are possible and two would give an even count). So an edge `s(z, w)` is unused, and
`cons` extends the trail. Trails in a finite graph have length at most `|E(G)|`, which bounds the
number of extensions.
-/

namespace SimpleGraph

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

omit [Fintype V] [DecidableEq V] [DecidableRel G.Adj] in
/-- The first step of a walk between distinct vertices. -/
theorem exists_first_edge {z b : V} (p : G.Walk z b) (hzb : z ≠ b) :
    ∃ u, G.Adj z u ∧ s(z, u) ∈ p.edges := by
  cases p with
  | nil => exact absurd rfl hzb
  | cons h q => exact ⟨_, h, by simp⟩

/-- Parity step: if the trail `p` from `z ∉ B` to `b ≠ z` uses the edge `s(z, u)`, then one of the
two `P`-neighbours of `z` is joined to `z` by an edge not used by `p`. -/
theorem exists_unused_inner_nbr {P : Finset V}
    (hP : ∀ v ∈ P, 2 ≤ innerDeg G P v ∧ innerDeg G P v ≤ 3)
    {z b u : V} {p : G.Walk z b} (ht : p.IsTrail) (hpP : ∀ x ∈ p.support, x ∈ P)
    (hzB : z ∉ branchSet G P) (hzb : z ≠ b) (hu : G.Adj z u) (hus : s(z, u) ∈ p.edges) :
    ∃ w ∈ innerNbrs G P z, w ≠ u ∧ s(z, w) ∉ p.edges := by
  have hzP : z ∈ P := hpP z (Walk.start_mem_support p)
  have hdeg : innerDeg G P z = 2 := innerDeg_eq_two G hP hzP hzB
  have huN : u ∈ innerNbrs G P z :=
    (mem_innerNbrs G).2 ⟨hu, hpP u (p.snd_mem_support_of_mem_edges hus)⟩
  have hcard : 1 < (innerNbrs G P z).card := by
    unfold innerDeg at hdeg
    omega
  obtain ⟨w, hwN, hwu⟩ : ∃ w ∈ innerNbrs G P z, w ≠ u := by
    obtain ⟨a, ha, c, hc, hac⟩ := Finset.one_lt_card.1 hcard
    by_cases hau : a = u
    · exact ⟨c, hc, fun h => hac (hau.trans h.symm)⟩
    · exact ⟨a, ha, hau⟩
  refine ⟨w, hwN, hwu, ?_⟩
  intro hws
  set L := p.edges.filter (fun e => z ∈ e) with hL
  have hcount : p.edges.countP (fun e => z ∈ e) = L.length := by
    rw [hL, List.countP_eq_length_filter]
  have hnd : L.Nodup := ht.edges_nodup.filter _
  have hsub : ∀ e ∈ L, e = s(z, u) ∨ e = s(z, w) := by
    intro e he
    rw [hL, List.mem_filter] at he
    obtain ⟨hep, hze⟩ := he
    have hze' : z ∈ e := by simpa using hze
    obtain ⟨x, rfl⟩ := Sym2.mem_iff_exists.mp hze'
    have hadj : G.Adj z x := (G.mem_edgeSet).1 (p.edges_subset_edgeSet hep)
    have hxP : x ∈ P := hpP x (p.snd_mem_support_of_mem_edges hep)
    have hxN : x ∈ innerNbrs G P z := (mem_innerNbrs G).2 ⟨hadj, hxP⟩
    by_cases hxu : x = u
    · left
      rw [hxu]
    · right
      have hwx : w = x :=
        eq_of_mem_innerNbrs_of_card_two G hdeg huN hwN hxN hwu.symm (Ne.symm hxu)
      rw [← hwx]
  have hup : L.length ≤ 2 := by
    rw [← List.toFinset_card_of_nodup hnd]
    have hfin : L.toFinset ⊆ {s(z, u), s(z, w)} := by
      intro e he
      rw [List.mem_toFinset] at he
      simpa using hsub e he
    exact (Finset.card_le_card hfin).trans Finset.card_le_two
  have huL : s(z, u) ∈ L := List.mem_filter.2 ⟨hus, by simp⟩
  have hwL : s(z, w) ∈ L := List.mem_filter.2 ⟨hws, by simp⟩
  have hne : s(z, u) ≠ s(z, w) := fun h => hwu (Sym2.congr_right.mp h).symm
  have hlow : 2 ≤ L.length := by
    rw [← List.toFinset_card_of_nodup hnd]
    have hsub2 : ({s(z, u), s(z, w)} : Finset (Sym2 V)) ⊆ L.toFinset := by
      intro e he
      simp only [Finset.mem_insert, Finset.mem_singleton] at he
      rcases he with rfl | rfl
      · exact List.mem_toFinset.2 huL
      · exact List.mem_toFinset.2 hwL
    have := Finset.card_le_card hsub2
    rwa [Finset.card_pair hne] at this
  have heven : Even (p.edges.countP (fun e => z ∈ e)) := by
    rw [hcount]
    have h2 : L.length = 2 := by omega
    rw [h2]
    exact even_two
  have hodd := (ht.even_countP_edges_iff z).1 heven hzb
  exact hodd.1 rfl

/-- Growing a trail at its start: a trail from `z` to a branch vertex `b`, with all vertices in `P`
and interior outside `B`, extends to a thread containing all of its edges. The bound `m` controls
the number of extension steps: trails have length at most `|E(G)|`. -/
theorem exists_thread_of_walk {P : Finset V}
    (hP : ∀ v ∈ P, 2 ≤ innerDeg G P v ∧ innerDeg G P v ≤ 3) {b : V}
    (hbB : b ∈ branchSet G P) :
    ∀ (m : ℕ) {z : V} (p : G.Walk z b), G.edgeFinset.card < p.length + m → p.IsTrail →
      (∀ x ∈ p.support, x ∈ P) → Interior G (branchSet G P) p → 0 < p.length →
      ∃ (u : V) (q : G.Walk u b), IsThread G P q ∧ ∀ e ∈ p.edges, e ∈ q.edges := by
  intro m
  induction m with
  | zero =>
    intro z p hlen ht _ _ _
    have := ht.length_le_card_edgeFinset
    omega
  | succ m ih =>
    intro z p hlen ht hpP hI hpos
    by_cases hzB : z ∈ branchSet G P
    · exact ⟨z, p, ⟨hpos, ht, hpP, hzB, hbB, hI⟩, fun _ h => h⟩
    · have hzb : z ≠ b := fun h => hzB (h ▸ hbB)
      obtain ⟨u, hu, hus⟩ := exists_first_edge G p hzb
      obtain ⟨w, hwN, hwu, hws⟩ := exists_unused_inner_nbr G hP ht hpP hzB hzb hu hus
      have hwmem := (mem_innerNbrs G).1 hwN
      have hwz : G.Adj w z := hwmem.1.symm
      have ht2 : (Walk.cons hwz p).IsTrail :=
        (Walk.isTrail_cons _ _).2 ⟨ht, by rw [Sym2.eq_swap]; exact hws⟩
      have hP2 : ∀ x ∈ (Walk.cons hwz p).support, x ∈ P := by
        intro x hx
        rw [Walk.support_cons, List.mem_cons] at hx
        rcases hx with rfl | hx
        · exact hwmem.2
        · exact hpP x hx
      have hI2 : Interior G (branchSet G P) (Walk.cons hwz p) :=
        (interior_cons_iff G _ _ _).2 ⟨fun _ => hzB, hI⟩
      have hlen2 : G.edgeFinset.card < (Walk.cons hwz p).length + m := by
        rw [Walk.length_cons]
        omega
      obtain ⟨u', q, hq, hsub⟩ :=
        ih (Walk.cons hwz p) hlen2 ht2 hP2 hI2 (by simp)
      refine ⟨u', q, hq, fun e he => hsub e ?_⟩
      rw [Walk.edges_cons]
      exact List.mem_cons_of_mem _ he

/-- Existence of threads: for a branch vertex `b` and a neighbour `y ∈ P` of `b`, some thread of
`P` uses the edge `s(b, y)`. The thread may be a loop at `b`. -/
theorem exists_thread_through_edge {P : Finset V}
    (hP : ∀ v ∈ P, 2 ≤ innerDeg G P v ∧ innerDeg G P v ≤ 3) {b y : V}
    (hbB : b ∈ branchSet G P) (hby : G.Adj b y) (hyP : y ∈ P) :
    ∃ (u v : V) (q : G.Walk u v), IsThread G P q ∧ s(b, y) ∈ q.edges := by
  have hbP : b ∈ P := (Finset.mem_filter.1 hbB).1
  have hpt : (Walk.cons hby.symm (Walk.nil : G.Walk b b)).IsTrail :=
    (Walk.isTrail_cons _ _).2 ⟨Walk.IsTrail.nil, by simp⟩
  have hpP : ∀ x ∈ (Walk.cons hby.symm (Walk.nil : G.Walk b b)).support, x ∈ P := by
    intro x hx
    simp only [Walk.support_cons, Walk.support_nil, List.mem_cons,
      List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact hyP
    · exact hbP
  have hI : Interior G (branchSet G P) (Walk.cons hby.symm (Walk.nil : G.Walk b b)) :=
    (interior_cons_iff G _ _ _).2 ⟨fun h => by simp at h, trivial⟩
  obtain ⟨u, q, hq, hsub⟩ :=
    exists_thread_of_walk G hP hbB (G.edgeFinset.card) (Walk.cons hby.symm Walk.nil)
      (by rw [Walk.length_cons]; omega) hpt hpP hI (by simp)
  refine ⟨u, b, q, hq, ?_⟩
  rw [Sym2.eq_swap]
  exact hsub _ (by simp)

end SimpleGraph
