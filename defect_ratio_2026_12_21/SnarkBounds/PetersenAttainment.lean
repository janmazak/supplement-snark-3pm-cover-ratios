module

public import SnarkBounds.PetersenGraph
public import SnarkBounds.MatchingFamilies
public import Cubic.Petersen.PerfectMatchings
public import Cubic.Matching.External.Edmonds

@[expose] public section

/-!
# Petersen attainment of the defect bound

The Petersen graph attains the ratio `4/5` of the defect bound: `maxCovered petersenGraph 3 = 12`
out of fifteen edges. The upper bound uses the shared classification
`Cubic.Petersen.perfectMatching_reflection`: every perfect matching of the Petersen graph is one of
the six canonical rows `computedMatchings`, which are the rows `sharedRows` of this consumer
(`Cubic.Petersen.computedMatchings_eq`). Covering counts are then computed on the row lists, and
three rows covering twelve edges give the lower bound.
-/

namespace SnarkBounds

open SimpleGraph Finset

lemma petersenEdgesList_nodup : petersenEdgesList.Nodup := by decide

/-- The six canonical rows, in the order of `Cubic.Petersen.computedMatchings_eq`. -/
def sharedRows : List (List (Sym2 (Fin 10))) :=
  [[s(0, 1), s(2, 3), s(4, 9), s(5, 7), s(6, 8)], [s(0, 1), s(3, 4), s(2, 7), s(9, 6), s(8, 5)],
   [s(1, 2), s(3, 4), s(0, 5), s(7, 9), s(6, 8)], [s(1, 2), s(4, 0), s(3, 8), s(5, 7), s(9, 6)],
   [s(2, 3), s(4, 0), s(1, 6), s(7, 9), s(8, 5)], [s(0, 5), s(1, 6), s(2, 7), s(3, 8), s(4, 9)]]

lemma mem_sharedRows_of_computed {m : List (Sym2 (Fin 10))}
    (hm : m ∈ Cubic.Petersen.computedMatchings) : m ∈ sharedRows := by
  rw [Cubic.Petersen.computedMatchings_eq] at hm
  exact hm

lemma sharedRows_nodup : ∀ m ∈ sharedRows, m.Nodup := by decide

lemma sharedRows_subset : ∀ m ∈ sharedRows, ∀ e ∈ m, e ∈ petersenEdgesList := by
  decide

lemma sharedRows_offDiag : ∀ m ∈ sharedRows, ∀ e ∈ m, ¬ e.IsDiag := by decide

lemma sharedRows_valid : ∀ m ∈ sharedRows, ∀ v : Fin 10,
    (m.filter (fun e => decide (v ∈ e))).length = 1 := by
  decide

/-- Any three canonical rows cover at most twelve of the fifteen edges. -/
lemma sharedRows_cover_le : ∀ m1 ∈ sharedRows, ∀ m2 ∈ sharedRows,
    ∀ m3 ∈ sharedRows,
      (petersenEdgesList.filter (fun e => decide (e ∈ m1 ∨ e ∈ m2 ∨ e ∈ m3))).length ≤ 12 := by
  decide

/-- The union of three lists of Petersen edges has the cardinality of the filtered edge list. -/
lemma card_union_three_eq (m1 m2 m3 : List (Sym2 (Fin 10)))
    (h1 : ∀ e ∈ m1, e ∈ petersenEdgesList) (h2 : ∀ e ∈ m2, e ∈ petersenEdgesList)
    (h3 : ∀ e ∈ m3, e ∈ petersenEdgesList) :
    (m1.toFinset ∪ m2.toFinset ∪ m3.toFinset).card =
      (petersenEdgesList.filter (fun e => decide (e ∈ m1 ∨ e ∈ m2 ∨ e ∈ m3))).length := by
  have key : m1.toFinset ∪ m2.toFinset ∪ m3.toFinset =
      (petersenEdgesList.filter (fun e => decide (e ∈ m1 ∨ e ∈ m2 ∨ e ∈ m3))).toFinset := by
    ext e
    simp only [Finset.mem_union, List.mem_toFinset, List.mem_filter, decide_eq_true_eq]
    constructor
    · rintro ((h | h) | h)
      · exact ⟨h1 e h, Or.inl h⟩
      · exact ⟨h2 e h, Or.inr (Or.inl h)⟩
      · exact ⟨h3 e h, Or.inr (Or.inr h)⟩
    · rintro ⟨_, h | h | h⟩
      · exact Or.inl (Or.inl h)
      · exact Or.inl (Or.inr h)
      · exact Or.inr h
  rw [key, List.toFinset_card_of_nodup (petersenEdgesList_nodup.filter _)]

/-- The edge set of a row of the Petersen graph, as a perfect matching of `petersenGraph`. -/
lemma petersenMatching_isPerfect (m : List (Sym2 (Fin 10))) (hm : m ∈ sharedRows) :
    Cubic.Matching.IsPerfectMatchingEdges petersenGraph m.toFinset := by
  refine ⟨?_, ?_⟩
  · intro e he
    rw [List.mem_toFinset] at he
    apply SimpleGraph.mem_edgeFinset.mpr
    unfold petersenGraph
    rw [SimpleGraph.edgeSet_fromEdgeSet]
    exact ⟨Finset.mem_coe.mpr (List.mem_toFinset.mpr (sharedRows_subset m hm e he)),
      sharedRows_offDiag m hm e he⟩
  · intro v
    have hf : m.toFinset.filter (fun e => v ∈ e) = (m.filter (fun e => decide (v ∈ e))).toFinset := by
      ext e
      simp [List.mem_toFinset]
    rw [hf, List.toFinset_card_of_nodup ((sharedRows_nodup m hm).filter _)]
    exact sharedRows_valid m hm v

/-- The canonical row `m` as a perfect matching of `petersenGraph`. -/
def petersenPM (m : List (Sym2 (Fin 10))) (hm : m ∈ sharedRows) :
    Cubic.Matching.PerfectMatchingEdges petersenGraph :=
  ⟨m.toFinset, petersenMatching_isPerfect m hm⟩

/-- The shared perfect-matching predicate of the simple graph spanned by a perfect matching. -/
lemma sharedPerfectMatching_of_pm (M : Cubic.Matching.PerfectMatchingEdges petersenGraph) :
    Cubic.Matching.PerfectMatching Cubic.Petersen.graph
      (SimpleGraph.fromEdgeSet (M.val : Set (Sym2 (Fin 10)))) := by
  obtain ⟨hsub, hcard⟩ := M.property
  have hedge : ∀ e ∈ M.val, e ∈ petersenGraph.edgeSet := fun e he =>
    SimpleGraph.mem_edgeFinset.mp (hsub he)
  refine ⟨?_, ?_⟩
  · intro x y hxy
    rw [SimpleGraph.fromEdgeSet_adj] at hxy
    have h := hedge s(x, y) (Finset.mem_coe.mp hxy.1)
    simp only [petersenGraph, SimpleGraph.edgeSet_fromEdgeSet, Set.mem_sdiff] at h
    exact (SimpleGraph.fromEdgeSet_adj _).2 ⟨h.1, hxy.2⟩
  · intro v
    unfold Cubic.Matching.degree
    obtain ⟨e, he⟩ := Finset.card_eq_one.mp (hcard v)
    have heM : e ∈ M.val ∧ v ∈ e := by
      have h : e ∈ M.val.filter (fun e => v ∈ e) := by
        rw [he]
        exact Finset.mem_singleton_self e
      exact Finset.mem_filter.mp h
    obtain ⟨w, rfl⟩ := Sym2.mem_iff_exists.mp heM.2
    have hvw : v ≠ w := by
      intro h
      subst h
      exact (SimpleGraph.not_isDiag_of_mem_edgeSet _ (hedge _ heM.1)) (Sym2.mk_isDiag_iff.mpr rfl)
    have hnb : (SimpleGraph.fromEdgeSet (M.val : Set (Sym2 (Fin 10)))).neighborSet v = {w} := by
      ext x
      rw [SimpleGraph.mem_neighborSet, SimpleGraph.fromEdgeSet_adj, Set.mem_singleton_iff]
      constructor
      · rintro ⟨hx, hvx⟩
        have hmem : s(v, x) ∈ M.val.filter (fun e => v ∈ e) :=
          Finset.mem_filter.mpr ⟨Finset.mem_coe.mp hx, Sym2.mem_mk_left v x⟩
        rw [he, Finset.mem_singleton] at hmem
        exact (Sym2.congr_right.mp hmem)
      · rintro rfl
        exact ⟨Finset.mem_coe.mpr heM.1, hvw⟩
    rw [hnb, Set.ncard_singleton]

/-- Every perfect matching of the Petersen graph is one of the six canonical rows. -/
lemma perfectMatching_mem_rows (M : Cubic.Matching.PerfectMatchingEdges petersenGraph) :
    ∃ m ∈ sharedRows, M.val = m.toFinset := by
  classical
  obtain ⟨hsub, -⟩ := M.property
  obtain ⟨m, hm, hHm⟩ := Cubic.Petersen.perfectMatching_reflection _ (sharedPerfectMatching_of_pm M)
  have hrow : m ∈ sharedRows := mem_sharedRows_of_computed hm
  have hoff : ∀ e ∈ m.toFinset, ¬ e.IsDiag := fun e he =>
    sharedRows_offDiag m hrow e (List.mem_toFinset.mp he)
  have hMoff : ∀ e ∈ M.val, ¬ e.IsDiag := fun e he =>
    SimpleGraph.not_isDiag_of_mem_edgeSet _ (SimpleGraph.mem_edgeFinset.mp (hsub he))
  refine ⟨m, hrow, ?_⟩
  ext e
  have hE := congrArg SimpleGraph.edgeSet hHm
  rw [SimpleGraph.edgeSet_fromEdgeSet, SimpleGraph.edgeSet_fromEdgeSet] at hE
  constructor
  · intro he
    have h : e ∈ ((M.val : Set (Sym2 (Fin 10))) \ Sym2.diagSet) := ⟨he, hMoff e he⟩
    rw [hE] at h
    exact Finset.mem_coe.mp h.1
  · intro he
    have h : e ∈ ((m.toFinset : Set (Sym2 (Fin 10))) \ Sym2.diagSet) :=
      ⟨Finset.mem_coe.mpr he, hoff e he⟩
    rw [← hE] at h
    exact Finset.mem_coe.mp h.1

/-- The union of any three perfect matchings of the Petersen graph has at most twelve edges. -/
lemma petersen_union_three_le (M1 M2 M3 : Cubic.Matching.PerfectMatchingEdges petersenGraph) :
    (M1.val ∪ M2.val ∪ M3.val).card ≤ 12 := by
  obtain ⟨m1, hm1, e1⟩ := perfectMatching_mem_rows M1
  obtain ⟨m2, hm2, e2⟩ := perfectMatching_mem_rows M2
  obtain ⟨m3, hm3, e3⟩ := perfectMatching_mem_rows M3
  rw [e1, e2, e3, card_union_three_eq m1 m2 m3 (sharedRows_subset m1 hm1)
    (sharedRows_subset m2 hm2) (sharedRows_subset m3 hm3)]
  exact sharedRows_cover_le m1 hm1 m2 hm2 m3 hm3

theorem petersen_nonempty_perfectMatching : Nonempty (Cubic.Matching.PerfectMatchingEdges petersenGraph) :=
  ⟨petersenPM petersenM0List (by decide)⟩

/-- Petersen attains the ratio: `maxCovered petersenGraph 3 = 12`, that is `12/15 = 4/5`. -/
theorem petersen_maxCovered_three :
    haveI : Nonempty (Cubic.Matching.PerfectMatchingEdges petersenGraph) := petersen_nonempty_perfectMatching
    maxCovered petersenGraph 3 = 12 := by
  have : Nonempty (Cubic.Matching.PerfectMatchingEdges petersenGraph) := petersen_nonempty_perfectMatching
  apply le_antisymm
  · apply maxCovered_three_le_of_all
    exact petersen_union_three_le
  · apply maxCovered_three_ge_of_witness petersenGraph 12
      (petersenPM petersenM0List (by decide)) (petersenPM petersenM1List (by decide))
      (petersenPM petersenM2List (by decide))
    show 12 ≤ (petersenM0List.toFinset ∪ petersenM1List.toFinset ∪ petersenM2List.toFinset).card
    rw [card_union_three_eq petersenM0List petersenM1List petersenM2List
      (sharedRows_subset petersenM0List (by decide)) (sharedRows_subset petersenM1List (by decide))
      (sharedRows_subset petersenM2List (by decide))]
    decide

end SnarkBounds
