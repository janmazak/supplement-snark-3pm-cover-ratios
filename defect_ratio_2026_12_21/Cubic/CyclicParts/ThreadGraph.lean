module
public import Mathlib.Combinatorics.SimpleGraph.Paths
public import Mathlib.Data.Finset.Card

@[expose] public section

/-!
# Threads of a degree-bounded induced subgraph

Leaf module for the thread construction of task S1 (task file section 5.11a, suppression of
degree-2 vertices). Let `G` be a finite simple graph and `P` a finite vertex set such that every
vertex of `P` has degree between `2` and `3` in `G[P]`. The branch set `B` is the set of vertices of
`P` of degree `3` in `G[P]`; the other vertices of `P` have degree `2`.

A *thread* is a nonempty trail of `G` inside `P` whose two ends lie in `B` and whose interior
vertices (all vertices except the first and the last) lie outside `B`. Threads are the edges of the
suppressed multigraph `H` on `B`.

This module proves the local structure facts needed to identify the threads through a branch
vertex and an incident edge:

* `innerDeg_eq_two`: a vertex of `P` outside `B` has degree exactly `2` in `G[P]`;
* `eq_of_mem_innerNbrs_of_card_two`: a degree-2 vertex has at most two neighbours in `P`;
* `support_eq_of_thread_suffix`: a thread is determined by its first edge. Two threads
  that start with the same edge `a y` have the same support, hence the same ends.

Nothing here depends on the Graph library; the multigraph wrapper is a separate step.
-/

namespace SimpleGraph

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- The neighbours of `v` inside `P`, i.e. the neighbourhood of `v` in `G[P]`. -/
def innerNbrs (P : Finset V) (v : V) : Finset V :=
  Finset.univ.filter fun w => G.Adj v w ∧ w ∈ P

/-- The degree of `v` in `G[P]`. -/
def innerDeg (P : Finset V) (v : V) : ℕ :=
  (innerNbrs G P v).card

/-- The branch set: vertices of `P` of degree `3` in `G[P]`. -/
def branchSet (P : Finset V) : Finset V :=
  P.filter fun v => innerDeg G P v = 3

/-- Interior condition on a walk: every vertex of `p` other than its first and last vertex lies
outside `B`. Recursion: the second vertex of `cons h p` is interior exactly when `p` is nonempty. -/
def Interior (B : Finset V) {a b : V} : G.Walk a b → Prop
  | .nil => True
  | .cons (v := y) _ p => (0 < p.length → y ∉ B) ∧ Interior B p

/-- A thread of `G` inside `P`: a nonempty trail with all vertices in `P`, ends in the branch set,
and interior outside the branch set. -/
structure IsThread (P : Finset V) {u v : V} (p : G.Walk u v) : Prop where
  pos : 0 < p.length
  trail : p.IsTrail
  inP : ∀ x ∈ p.support, x ∈ P
  start : u ∈ branchSet G P
  finish : v ∈ branchSet G P
  interior : Interior G (branchSet G P) p

theorem mem_innerNbrs {P : Finset V} {v w : V} :
    w ∈ innerNbrs G P v ↔ G.Adj v w ∧ w ∈ P := by
  simp [innerNbrs]

omit [Fintype V] [DecidableEq V] [DecidableRel G.Adj] in
theorem interior_cons_iff (B : Finset V) {a y b : V} (h : G.Adj a y) (p : G.Walk y b) :
    Interior G B (Walk.cons h p) ↔ (0 < p.length → y ∉ B) ∧ Interior G B p :=
  Iff.rfl

/-- A vertex of `P` outside the branch set has degree exactly `2` in `G[P]`, when all vertices
of `P` have degree between `2` and `3`. -/
theorem innerDeg_eq_two {P : Finset V} (hP : ∀ v ∈ P, 2 ≤ innerDeg G P v ∧ innerDeg G P v ≤ 3)
    {y : V} (hy : y ∈ P) (hB : y ∉ branchSet G P) : innerDeg G P y = 2 := by
  have h := hP y hy
  have hne : innerDeg G P y ≠ 3 := by
    intro h3
    exact hB (Finset.mem_filter.mpr ⟨hy, h3⟩)
  omega

/-- Two neighbours of a degree-2 vertex that differ from a third neighbour coincide. -/
theorem eq_of_mem_innerNbrs_of_card_two {P : Finset V} {y a z z' : V}
    (hdeg : innerDeg G P y = 2)
    (ha : a ∈ innerNbrs G P y) (hz : z ∈ innerNbrs G P y) (hz' : z' ∈ innerNbrs G P y)
    (haz : a ≠ z) (haz' : a ≠ z') : z = z' := by
  by_contra hne
  have hsub : ({a, z, z'} : Finset V) ⊆ innerNbrs G P y := by
    intro w hw
    simp only [Finset.mem_insert, Finset.mem_singleton] at hw
    rcases hw with rfl | rfl | rfl <;> assumption
  have hcard : ({a, z, z'} : Finset V).card = 3 := by
    rw [Finset.card_insert_of_notMem, Finset.card_pair hne]
    simp [haz, haz']
  have hle := Finset.card_le_card hsub
  unfold innerDeg at hdeg
  omega

/-- Threads are determined by their first edge: two walks `cons hay p` and `cons hay q` that are
both threads (with a common first step `a y`) have the same support. Induction along the common
initial segment. The degree-2 hypothesis at interior vertices forces the next vertex. -/
theorem support_eq_of_thread_suffix {P : Finset V}
    (hP : ∀ v ∈ P, 2 ≤ innerDeg G P v ∧ innerDeg G P v ≤ 3) :
    ∀ {y b : V} (p : G.Walk y b) {a c : V} (hay : G.Adj a y) (q : G.Walk y c),
      (Walk.cons hay p).IsTrail → (∀ x ∈ (Walk.cons hay p).support, x ∈ P) →
      Interior G (branchSet G P) (Walk.cons hay p) → b ∈ branchSet G P →
      (Walk.cons hay q).IsTrail → (∀ x ∈ (Walk.cons hay q).support, x ∈ P) →
      Interior G (branchSet G P) (Walk.cons hay q) → c ∈ branchSet G P →
      (Walk.cons hay p).support = (Walk.cons hay q).support := by
  intro y b p
  induction p with
  | nil =>
    intro a c hay q _ _ _ hpB _ _ hqI _
    cases q with
    | nil => rfl
    | cons hq q' =>
      exfalso
      exact ((interior_cons_iff G _ _ _).1 hqI).1 (by simp) hpB
  | @cons u z w h2 p2 ih =>
    intro a c hay q hpt hpP hpI hpB hqt hqP hqI hqB
    have huB : u ∉ branchSet G P := ((interior_cons_iff G _ _ _).1 hpI).1 (by simp)
    cases q with
    | nil => exact absurd hqB huB
    | @cons _ z' _ hq q' =>
      have hsP := (Walk.isTrail_cons _ _).mp hpt
      have hsQ := (Walk.isTrail_cons _ _).mp hqt
      have haz : a ≠ z := by
        rintro rfl
        exact hsP.2 (by simp [Walk.edges_cons, Sym2.eq_swap])
      have haz' : a ≠ z' := by
        rintro rfl
        exact hsQ.2 (by simp [Walk.edges_cons, Sym2.eq_swap])
      have huP : u ∈ P := hpP u (by simp)
      have haP : a ∈ P := hpP a (by simp)
      have hzP : z ∈ P := hpP z (by simp [Walk.start_mem_support])
      have hz'P : z' ∈ P := hqP z' (by simp [Walk.start_mem_support])
      have hdeg := innerDeg_eq_two G hP huP huB
      have hzN : z ∈ innerNbrs G P u := (mem_innerNbrs G).2 ⟨h2, hzP⟩
      have hz'N : z' ∈ innerNbrs G P u := (mem_innerNbrs G).2 ⟨hq, hz'P⟩
      have haN : a ∈ innerNbrs G P u := (mem_innerNbrs G).2 ⟨hay.symm, haP⟩
      have hzz := eq_of_mem_innerNbrs_of_card_two G hdeg haN hzN hz'N haz haz'
      subst hzz
      have ihres := ih (hay := h2) q' hpt.of_cons
        (fun x hx => hpP x (by rw [Walk.support_cons]; exact List.mem_cons_of_mem _ hx))
        ((interior_cons_iff G _ _ _).1 hpI).2 hpB hqt.of_cons
        (fun x hx => hqP x (by rw [Walk.support_cons]; exact List.mem_cons_of_mem _ hx))
        ((interior_cons_iff G _ _ _).1 hqI).2 hqB
      simp only [Walk.support_cons] at ihres ⊢
      rw [ihres]

end SimpleGraph
