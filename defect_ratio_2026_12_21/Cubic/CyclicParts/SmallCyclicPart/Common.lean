module
public import Cubic.CyclicParts.ThreadCubic
public import Cubic.CyclicParts.ThreadLiftCycle

@[expose] public section

/-!
# Shared facts for the Lemma M cases of the small cyclic part

Task A6.7 (Lemma T assembly). The three cases of Lemma M applied to the thread multigraph
(`threadGraph_isK4_or_K33_or_theta2`) are closed in `K4`, `K33`, `Theta2`. This module
collects what they share:

* `thread_mem_edgeSet`: every thread is an edge of `threadGraph G P`;
* `four_incident`: a branch vertex has at most three incident threads (degree `3`);
* `cycleOfWalk`: a closed walk with nodup edges and nodup departure vertices is a cycle
  of the thread multigraph (the cycle fields are supplied, not left as placeholders);
* `lift_cycle_eq`: the lift of a thread cycle (`lift_isCycle`) has the length prescribed by
  the list of its threads, `Σ (thrInner + 1)`.
-/

open scoped Graph

namespace SimpleGraph

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- Every thread is an edge of the thread multigraph. -/
theorem thread_mem_edgeSet {P : Finset V} (t : Thread G P) : t ∈ E(threadGraph G P) := by
  obtain ⟨a, rfl⟩ := exists_threadMk G t
  have hl : (threadGraph G P).IsLink (threadMk G a) a.1 a.2.1 :=
    ⟨a, rfl, Or.inl ⟨rfl, rfl⟩⟩
  exact hl.edge_mem

/-- Four pairwise distinct threads incident to a branch vertex are impossible, since the
thread multigraph has degree `3` at every branch vertex. -/
theorem four_incident {P : Finset V}
    (hP : ∀ v ∈ P, 2 ≤ innerDeg G P v ∧ innerDeg G P v ≤ 3)
    {w : V} (hw : w ∈ branchSet G P) {t0 t1 t2 t3 : Thread G P}
    (h0 : (threadGraph G P).Inc t0 w) (h1 : (threadGraph G P).Inc t1 w)
    (h2 : (threadGraph G P).Inc t2 w) (h3 : (threadGraph G P).Inc t3 w)
    (n01 : t0 ≠ t1) (n02 : t0 ≠ t2) (n03 : t0 ≠ t3)
    (n12 : t1 ≠ t2) (n13 : t1 ≠ t3) (n23 : t2 ≠ t3) : False := by
  classical
  have hdeg := threadGraph_degree_branch G hP hw
  unfold Graph.degree at hdeg
  let S : Finset (Thread G P) := {t0, t1, t2, t3}
  have hS : S.card = 4 := by
    simp only [S]
    rw [Finset.card_insert_of_notMem (by simp [n01, n02, n03]),
      Finset.card_insert_of_notMem (by simp [n12, n13]),
      Finset.card_insert_of_notMem (by simp [n23]), Finset.card_singleton]
  have hSp : ∀ t ∈ S, (threadGraph G P).Inc t w := by
    intro t ht
    simp only [S, Finset.mem_insert, Finset.mem_singleton] at ht
    rcases ht with rfl | rfl | rfl | rfl <;> assumption
  have : Fintype {t : Thread G P // (threadGraph G P).Inc t w} := Fintype.ofFinite _
  have hcard : (S.subtype (fun t => (threadGraph G P).Inc t w)).card = 4 := by
    rw [Finset.card_subtype, Finset.filter_true_of_mem hSp, hS]
  have hle := Finset.card_le_univ (S.subtype (fun t => (threadGraph G P).Inc t w))
  rw [Nat.card_eq_fintype_card] at hdeg
  omega

/-- A closed walk with nodup edges and nodup departure vertices is an elementary cycle. -/
def cycleOfWalk {β : Type*} {H : Graph V β} {x : V} (w : H.Walk x x) (hpos : 0 < w.length)
    (htrail : w.IsTrail) (htails : w.tails.Nodup) : Graph.Walk.Cycle (G := H) where
  base := x
  walk := w
  nonempty := hpos
  trail := htrail
  simple := htails

/-- The lift of a thread cycle has length `Σ (thrInner + 1)` over its thread list `L`; if this sum
equals `N`, the lift is a cycle of length `N`. -/
theorem lift_cycle_eq {P : Finset V} (hP : ∀ v ∈ P, 2 ≤ innerDeg G P v ∧ innerDeg G P v ≤ 3)
    {C : Graph.Walk.Cycle (G := threadGraph G P)} {L : List (Thread G P)}
    (hL : C.walk.edges = L) {N : ℕ} (hN : (L.map fun t => thrInner G t + 1).sum = N) :
    ∃ (u : V) (q : G.Walk u u), q.IsCycle ∧ q.length = N := by
  obtain ⟨q, hq, -, -, hlen, -⟩ := lift_isCycle G hP C
  exact ⟨_, q, hq, by rw [hlen, hL]; exact hN⟩

end SimpleGraph
