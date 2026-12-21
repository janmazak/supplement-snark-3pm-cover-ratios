module
public import Cubic.Petersen.Basic
public import Cubic.Matching.Definitions
public import Mathlib.Combinatorics.SimpleGraph.DegreeSum

@[expose] public section

/-!
# Perfect matchings of the Petersen graph

The finite list uses the edge order of `petersenEdges`. Membership in the
computed list is equivalent to the one-edge-at-each-vertex predicate for
canonical five-edge combinations. The file also contains the graph-level
reflection from an actual perfect matching to one of these canonical rows.
-/

namespace Cubic.Petersen

open Cubic.Matching

/-- Generate all length-`k` sublists in their inherited order. -/
def combinations : Nat → List α → List (List α)
  | 0, _ => [[]]
  | _ + 1, [] => []
  | k + 1, x :: xs =>
    (combinations k xs).map (fun l => x :: l) ++ combinations (k + 1) xs

/-- The number of edges of a list incident with a vertex. -/
def matchingDegreeCount (m : List (Sym2 (Fin 10))) (v : Fin 10) : Nat :=
  (m.filter (fun e => decide (v ∈ e))).length

/-- A list-level perfect matching condition. -/
def IsPerfectMatchingList (m : List (Sym2 (Fin 10))) : Prop :=
  ∀ v : Fin 10, matchingDegreeCount m v = 1

/-- Executable local check of the matching degree condition. -/
def isMatchingList (m : List (Sym2 (Fin 10))) : Bool :=
  (List.finRange 10).all fun v => matchingDegreeCount m v == 1

/-- Canonical length-five combinations satisfying the matching condition. -/
def computedMatchings : List (List (Sym2 (Fin 10))) :=
  (combinations 5 petersenEdges).filter isMatchingList

/-- The filter has exactly six rows. The proof uses kernel evaluation: the elaborator's
`decide` exceeds the default `maxRecDepth` on the 3003 candidate combinations. -/
theorem computedMatchings_length : computedMatchings.length = 6 := by decide +kernel

/-- The filter is sound for the list-level matching condition. -/
theorem computed_matching_sound (m : List (Sym2 (Fin 10)))
    (hm : m ∈ computedMatchings) :
    m ∈ combinations 5 petersenEdges ∧ IsPerfectMatchingList m := by
  rw [computedMatchings, List.mem_filter] at hm
  obtain ⟨hmem, hmatch⟩ := hm
  refine ⟨hmem, fun v => ?_⟩
  unfold isMatchingList at hmatch
  have hall := (List.all_eq_true.mp hmatch) v (List.mem_finRange v)
  exact beq_iff_eq.mp hall

/-- Exact filter reflection for canonical combinations. -/
theorem computed_matching_filter_iff (m : List (Sym2 (Fin 10)))
    (hmem : m ∈ combinations 5 petersenEdges) :
    m ∈ computedMatchings ↔ IsPerfectMatchingList m := by
  constructor
  · intro h
    exact (computed_matching_sound m h).2
  · intro h
    rw [computedMatchings, List.mem_filter]
    refine ⟨hmem, ?_⟩
    unfold isMatchingList
    rw [List.all_eq_true]
    intro v _
    have hv := h v
    simp [matchingDegreeCount] at hv ⊢
    exact hv

/-- Exact rows of the canonical matching filter. Kernel evaluation is used for the same
reason as `computedMatchings_length`: elaborator `decide` needs `maxRecDepth` 2000000 here. -/
theorem computedMatchings_eq : computedMatchings =
    [[s(0, 1), s(2, 3), s(4, 9), s(5, 7), s(6, 8)],
     [s(0, 1), s(3, 4), s(2, 7), s(9, 6), s(8, 5)],
     [s(1, 2), s(3, 4), s(0, 5), s(7, 9), s(6, 8)],
     [s(1, 2), s(4, 0), s(3, 8), s(5, 7), s(9, 6)],
     [s(2, 3), s(4, 0), s(1, 6), s(7, 9), s(8, 5)],
     [s(0, 5), s(1, 6), s(2, 7), s(3, 8), s(4, 9)]] := by
  decide +kernel

/-! ### Graph-to-list reflection -/

private theorem mem_combinations_of_sublist_length {m l : List (Sym2 (Fin 10))}
    {k : Nat} (hsub : m.Sublist l) (hlen : m.length = k) :
    m ∈ combinations k l := by
  induction l generalizing k m with
  | nil =>
    have h0 : m.length = 0 := by
      have hle := List.Sublist.length_le hsub
      simpa using hle
    have hm : m = [] := List.length_eq_zero_iff.mp h0
    subst hm
    have hk : k = 0 := by simpa using hlen.symm
    subst hk
    exact List.mem_singleton.mpr rfl
  | cons x xs ih =>
    cases k with
    | zero =>
      have hm : m = [] := List.length_eq_zero_iff.mp hlen
      subst hm
      exact List.mem_singleton.mpr rfl
    | succ k =>
      cases hsub with
      | cons _ h' =>
        exact List.mem_append.mpr (Or.inr (ih h' hlen))
      | cons_cons _ h' =>
        simp only [List.length_cons] at hlen
        exact List.mem_append.mpr
          (Or.inl (List.mem_map.mpr ⟨_, ih h' (by omega), rfl⟩))

/-- The edges of `petersenEdges` that lie in the simple graph `M`, in list order. -/
noncomputable def selectedEdges (M : SimpleGraph (Fin 10)) :
    List (Sym2 (Fin 10)) :=
  by classical exact petersenEdges.filter (fun e => decide (e ∈ M.edgeSet))

private theorem selectedEdges_mem_iff (M : SimpleGraph (Fin 10))
    (e : Sym2 (Fin 10)) :
    e ∈ selectedEdges M ↔ e ∈ petersenEdges ∧ e ∈ M.edgeSet := by
  classical
  unfold selectedEdges
  rw [List.mem_filter]
  simp only [decide_eq_true_eq]

private theorem selectedEdges_nodup (M : SimpleGraph (Fin 10)) :
    (selectedEdges M).Nodup := by
  classical
  exact List.Nodup.filter _ edgeList_nodup

private theorem selectedEdges_incident_unique
    (M : SimpleGraph (Fin 10)) (hM : PerfectMatching graph M) :
    ∀ v : Fin 10, ExistsUnique fun e : Sym2 (Fin 10) =>
      e ∈ petersenEdges ∧ e ∈ selectedEdges M ∧ v ∈ e := by
  classical
  intro v
  obtain ⟨w, hw⟩ := Set.ncard_eq_one.mp (hM.2 v)
  have hwmem : w ∈ M.neighborSet v := by
    rw [hw]
    exact Set.mem_singleton w
  have hwadj : M.Adj v w := (SimpleGraph.mem_neighborSet M v w).mp hwmem
  have hwedge : s(v, w) ∈ M.edgeSet := by
    rw [SimpleGraph.mem_edgeSet]
    exact hwadj
  have hwP : s(v, w) ∈ petersenEdges := by
    have hG := hM.1 hwadj
    change s(v, w) ∈ petersenEdges.toFinset ∧ v ≠ w at hG
    exact List.mem_toFinset.mp hG.1
  refine ⟨s(v, w), ⟨hwP, ?_, Sym2.mem_mk_left v w⟩, ?_⟩
  · exact (selectedEdges_mem_iff M _).mpr ⟨hwP, hwedge⟩
  · intro e he
    obtain ⟨heP, heS, hev⟩ := he
    have heM : e ∈ M.edgeSet :=
      ((selectedEdges_mem_iff M e).mp heS).2
    induction e using Sym2.ind with
    | _ a b =>
      rw [Sym2.mem_iff] at hev
      rcases hev with rfl | rfl
      · have hab : M.Adj v b := (SimpleGraph.mem_edgeSet M).mp heM
        have hbmem : b ∈ M.neighborSet v :=
          (SimpleGraph.mem_neighborSet M v b).mpr hab
        rw [hw] at hbmem
        subst b
        rfl
      · have hab : M.Adj a v := (SimpleGraph.mem_edgeSet M).mp heM
        have hamem : a ∈ M.neighborSet v :=
          (SimpleGraph.mem_neighborSet M v a).mpr hab.symm
        rw [hw] at hamem
        subst a
        exact Sym2.eq_swap

/-- The selected edges of a perfect matching of `graph` form a canonical five-edge row that
    satisfies the list-level matching condition. -/
theorem selectedEdges_canonical
    (M : SimpleGraph (Fin 10)) (hM : PerfectMatching graph M) :
    selectedEdges M ∈ combinations 5 petersenEdges ∧
      IsPerfectMatchingList (selectedEdges M) := by
  classical
  have hnod : (selectedEdges M).Nodup := selectedEdges_nodup M
  have hperf : IsPerfectMatchingList (selectedEdges M) := by
    intro v
    obtain ⟨estar, hstar, huniq⟩ := selectedEdges_incident_unique M hM v
    have hmem : estar ∈ (selectedEdges M).filter
        (fun e => decide (v ∈ e)) := by
      rw [List.mem_filter]
      exact ⟨hstar.2.1, by simp [hstar.2.2]⟩
    have hall : ∀ x ∈ (selectedEdges M).filter
        (fun e => decide (v ∈ e)), x = estar := by
      intro x hx
      rw [List.mem_filter] at hx
      exact huniq x ⟨((selectedEdges_mem_iff M x).mp hx.1).1, hx.1,
        of_decide_eq_true hx.2⟩
    have hcard : ((selectedEdges M).filter
        (fun e => decide (v ∈ e))).toFinset.card = 1 := by
      rw [Finset.card_eq_one]
      refine ⟨estar, ?_⟩
      ext x
      rw [List.mem_toFinset, Finset.mem_singleton]
      constructor
      · intro hx
        exact hall x hx
      · intro hx
        rw [hx]
        exact hmem
    have hnodf : ((selectedEdges M).filter
        (fun e => decide (v ∈ e))).Nodup := hnod.filter _
    change ((selectedEdges M).filter (fun e => decide (v ∈ e))).length = 1
    rw [← List.toFinset_card_of_nodup hnodf, hcard]
  refine ⟨?_, hperf⟩
  apply mem_combinations_of_sublist_length
    (by
      change (petersenEdges.filter (fun e => decide (e ∈ M.edgeSet))).Sublist
        petersenEdges
      exact List.filter_sublist)
  have hcount : (selectedEdges M).toFinset.card = 5 := by
    classical
    have hsum := M.sum_degrees_eq_twice_card_edges
    have hdeg : ∑ v : Fin 10, M.degree v = 10 := by
      calc
        ∑ v : Fin 10, M.degree v = ∑ _ : Fin 10, 1 := by
          apply Finset.sum_congr rfl
          intro v hv
          have hcard := SimpleGraph.card_neighborSet_eq_degree M v
          rw [Set.fintypeCard_eq_ncard] at hcard
          rw [← hcard]
          exact hM.2 v
        _ = 10 := by decide
    have hEdges : M.edgeFinset.card = 5 := by
      have heq : 10 = 2 * M.edgeFinset.card := hdeg.symm.trans hsum
      omega
    have hset : (selectedEdges M).toFinset = M.edgeFinset := by
      ext e
      rw [List.mem_toFinset, SimpleGraph.mem_edgeFinset]
      constructor
      · intro he
        exact ((selectedEdges_mem_iff M e).mp he).2
      · intro he
        have hP : e ∈ petersenEdges := by
          induction e using Sym2.ind with
          | _ a b =>
            have hab : M.Adj a b := (SimpleGraph.mem_edgeSet M).mp he
            exact List.mem_toFinset.mp (hM.1 hab).1
        exact (selectedEdges_mem_iff M e).mpr ⟨hP, he⟩
    rw [hset, hEdges]
  exact (List.toFinset_card_of_nodup hnod).symm.trans hcount

/-- The simple graph generated by the selected edges of a perfect matching is that matching. -/
theorem selectedEdges_graph_eq
    (M : SimpleGraph (Fin 10)) (hM : PerfectMatching graph M) :
    SimpleGraph.fromEdgeSet (selectedEdges M).toFinset = M := by
  classical
  ext u v
  constructor
  · intro h
    rw [SimpleGraph.fromEdgeSet_adj] at h
    have hsel : s(u, v) ∈ selectedEdges M :=
      List.mem_toFinset.mp h.1
    exact (SimpleGraph.mem_edgeSet M).mp
      ((selectedEdges_mem_iff M _).mp hsel).2
  · intro h
    have hMedge : s(u, v) ∈ M.edgeSet :=
      (SimpleGraph.mem_edgeSet M).mpr h
    have hG := hM.1 h
    change s(u, v) ∈ petersenEdges.toFinset ∧ u ≠ v at hG
    rw [SimpleGraph.fromEdgeSet_adj]
    refine ⟨List.mem_toFinset.mpr ?_, hG.2⟩
    exact (selectedEdges_mem_iff M _).mpr
      ⟨List.mem_toFinset.mp hG.1, hMedge⟩

/-- Every perfect matching of the Petersen graph is generated by one of the six canonical rows
    in `computedMatchings`. -/
theorem perfectMatching_reflection
    (M : SimpleGraph (Fin 10)) (hM : PerfectMatching graph M) :
    ∃ m : List (Sym2 (Fin 10)), m ∈ computedMatchings ∧
      M = SimpleGraph.fromEdgeSet m.toFinset := by
  obtain ⟨hcomb, hperf⟩ := selectedEdges_canonical M hM
  refine ⟨selectedEdges M, (computed_matching_filter_iff _ hcomb).mpr hperf, ?_⟩
  exact (selectedEdges_graph_eq M hM).symm

/-! ### The concrete converse -/

private theorem matchingDegree_eq_mathlib
    (G : SimpleGraph (Fin 10)) [DecidableRel G.Adj] (v : Fin 10) :
    Cubic.Matching.degree G v = G.degree v := by
  unfold Cubic.Matching.degree
  have hcard := SimpleGraph.card_neighborSet_eq_degree G v
  rw [Set.fintypeCard_eq_ncard] at hcard
  exact hcard

/-- Every row retained by the canonical filter is a graph-level perfect
matching.  The six cases are checked against the actual Petersen adjacency
relation and the actual degree-one carrier; this does not infer a graph
property from list incidence alone. -/
theorem computedMatching_perfectMatching
    (m : List (Sym2 (Fin 10))) (hm : m ∈ computedMatchings) :
    PerfectMatching graph (SimpleGraph.fromEdgeSet m.toFinset) := by
  rw [computedMatchings_eq] at hm
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl
  all_goals
    refine ⟨?_, ?_⟩
    · intro u v huv
      rw [SimpleGraph.fromEdgeSet_adj] at huv
      change s(u, v) ∈ petersenEdges.toFinset ∧ u ≠ v
      change s(u, v) ∈ _ ∧ u ≠ v at huv
      fin_cases u <;> fin_cases v <;> revert huv <;> decide
    · intro v
      rw [matchingDegree_eq_mathlib]
      fin_cases v <;> decide

end Cubic.Petersen
