module

public import SnarkBounds.MatchingFamilies
public import Mathlib.Combinatorics.SimpleGraph.Finite

@[expose] public section

open Finset SimpleGraph

namespace SnarkBounds.PrismSubstitution

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The project cubic predicate follows from the usual degree-three predicate. -/
private lemma projectCubic_of_shared (B : SimpleGraph V) [DecidableRel B.Adj]
    (hB : B.IsCubic) : SnarkBounds.IsCubic B := by
  intro v
  rw [SnarkBounds.incident_card_eq_neighborFinset, SimpleGraph.card_neighborFinset_eq_degree]
  exact hB v

/-- A 3-edge-connected cubic graph satisfies the odd-boundary hypothesis used
by the KKN bound. The even order rules out the whole vertex set as an odd shore. -/
private lemma oddBoundary_of_edgeBoundaryAtLeast_three (B : SimpleGraph V)
    [DecidableRel B.Adj] (hB : B.IsCubic)
    (hcut : SnarkBounds.EdgeBoundaryAtLeast B 3) :
    SnarkBounds.OddBoundaryGeThree B := by
  have hC := projectCubic_of_shared B hB
  have hEven := SnarkBounds.even_card_of_cubic B hC
  intro X hX
  have hXne : X.Nonempty := by
    apply Finset.card_pos.mp
    rcases hX with ⟨k, hk⟩
    omega
  have hXc : (univ \ X).Nonempty := by
    by_contra h
    have hEq : X = univ := by
      apply Finset.eq_univ_iff_forall.mpr
      intro v
      by_contra hv
      have : v ∈ univ \ X := by simp [hv]
      exact h ⟨v, this⟩
    subst X
    rcases hEven with ⟨n, hn⟩
    rcases hX with ⟨k, hk⟩
    simp only [card_univ] at hk
    omega
  exact hcut X hXne hXc

/-- An optimal triple exists since there are finitely many triples of perfect
matchings. -/
private lemma exists_optimal_triple (B : SimpleGraph V) [DecidableRel B.Adj]
    [Nonempty (Cubic.Matching.PerfectMatchingEdges B)] :
    ∃ M : MatchingFamily B 3, coveredBy B 3 M = maxCovered B 3 := by
  classical
  obtain ⟨M, hM, hmax⟩ := Finset.exists_mem_eq_sup (Finset.univ : Finset (MatchingFamily B 3))
    Finset.univ_nonempty (fun M => coveredBy B 3 M)
  exact ⟨M, by simpa [maxCovered] using hmax.symm⟩

/-- The three-edge-connected case of the seed lemma for prism substitution:
an optimal triple can be chosen to cover all three edges at some vertex. -/
theorem exists_optimal_triple_covering_vertex (B : SimpleGraph V) [DecidableRel B.Adj]
    [Nonempty V] (hB : B.IsCubic) (hcut : SnarkBounds.EdgeBoundaryAtLeast B 3) :
    ∃ (d : V) (M : MatchingFamily B 3), coveredBy B 3 M = maxCovered B 3 ∧
      ∀ e : B.edgeSet, d ∈ e.val → ∃ j, e.val ∈ (M j).val := by
  classical
  let hC := projectCubic_of_shared B hB
  have hOdd := oddBoundary_of_edgeBoundaryAtLeast_three B hB hcut
  obtain ⟨M₁, M₂, M₃, hKKN⟩ := SnarkBounds.kkn_twenty_seven_thirty_fifths B hC hOdd
  let _ : Nonempty (Cubic.Matching.PerfectMatchingEdges B) := ⟨M₁⟩
  have hKKNmax : 35 * maxCovered B 3 ≥ 27 * B.edgeFinset.card := by
    have hle := SnarkBounds.covered3Card_le_maxCovered_three B M₁ M₂ M₃
    linarith
  obtain ⟨M, hM⟩ := exists_optimal_triple B
  let U := familyUnion B 3 M
  by_contra hno
  push Not at hno
  have hmiss : ∀ v : V, ∃ e : B.edgeSet, v ∈ e.val ∧ e.val ∉ U := by
    intro v
    obtain ⟨e, he, hnot⟩ := hno v M hM
    refine ⟨e, he, ?_⟩
    intro hmem
    simp only [U, familyUnion, mem_biUnion, mem_univ, true_and] at hmem
    obtain ⟨j, hj⟩ := hmem
    exact hnot j hj
  have hlarge : 35 * U.card ≥ 27 * B.edgeFinset.card := by
    calc
      35 * U.card = 35 * coveredBy B 3 M := by simp [U, coveredBy]
      _ = 35 * maxCovered B 3 := by rw [hM]
      _ ≥ 27 * B.edgeFinset.card := hKKNmax
  have hUsub : (U : Set (Sym2 V)) ⊆ B.edgeSet := by
    intro e he
    change e ∈ familyUnion B 3 M at he
    simp only [familyUnion, mem_biUnion, mem_univ, true_and] at he
    obtain ⟨j, hj⟩ := he
    exact SimpleGraph.mem_edgeFinset.mp ((M j).property.1 hj)
  let H : SimpleGraph V := SimpleGraph.fromEdgeSet (U : Set (Sym2 V))
  have hdisj : Disjoint (U : Set (Sym2 V)) Sym2.diagSet := by
    rw [Set.disjoint_iff_inter_eq_empty]
    ext e
    simp only [Set.mem_inter_iff, Set.mem_empty_iff_false, iff_false]
    rintro ⟨heU, hediag⟩
    have heB : e ∈ B.edgeFinset := SimpleGraph.mem_edgeFinset.mpr (hUsub heU)
    exact B.not_isDiag_of_mem_edgeFinset heB (Sym2.mem_diagSet.mp hediag)
  have hEdgeSet : H.edgeSet = (U : Set (Sym2 V)) := by
    exact (SimpleGraph.edgeSet_eq_iff H (U : Set (Sym2 V))).2 ⟨rfl, hdisj⟩
  have hdeg : ∀ v : V, H.degree v ≤ 2 := by
    intro v
    have hsub : H.neighborFinset v ⊆ B.neighborFinset v := by
      intro w hw
      apply (B.mem_neighborFinset (v := v) w).mpr
      have hAdj : H.Adj v w := (H.mem_neighborFinset (v := v) w).mp hw
      have hSet := (SimpleGraph.fromEdgeSet_adj (U : Set (Sym2 V))).mp hAdj
      exact B.mem_edgeSet.mp (hUsub hSet.1)
    have hproper : H.neighborFinset v ⊂ B.neighborFinset v := by
      refine Finset.ssubset_iff_subset_ne.mpr ⟨hsub, ?_⟩
      intro heq
      obtain ⟨e, hve, hnot⟩ := hmiss v
      obtain ⟨a, b, hval⟩ : ∃ a b, e.val = s(a, b) :=
        Sym2.exists.mp ⟨e.val, rfl⟩
      have hvab : v = a ∨ v = b := by simpa [hval] using hve
      rcases hvab with hva | hvb
      · subst a
        have hbB : b ∈ B.neighborFinset v := by
          apply (B.mem_neighborFinset (v := v) b).mpr
          exact B.mem_edgeSet.mp (by simpa [hval] using e.property)
        have hbH : b ∈ H.neighborFinset v := by rw [heq]; exact hbB
        have hAdjH := (H.mem_neighborFinset (v := v) b).mp hbH
        have hmem : s(v, b) ∈ (U : Set (Sym2 V)) :=
          ((SimpleGraph.fromEdgeSet_adj (U : Set (Sym2 V))).mp hAdjH).1
        exact hnot (by simpa [hval] using hmem)
      · subst b
        have haB : a ∈ B.neighborFinset v := by
          apply (B.mem_neighborFinset (v := v) a).mpr
          have hAdj : B.Adj a v := B.mem_edgeSet.mp (by simpa [hval] using e.property)
          exact hAdj.symm
        have haH : a ∈ H.neighborFinset v := by rw [heq]; exact haB
        have hAdjH := ((H.mem_neighborFinset (v := v) a).mp haH).symm
        have hmem : s(a, v) ∈ (U : Set (Sym2 V)) :=
          ((SimpleGraph.fromEdgeSet_adj (U : Set (Sym2 V))).mp hAdjH).1
        exact hnot (by simpa [hval] using hmem)
    have hcard : (H.neighborFinset v).card < (B.neighborFinset v).card :=
      Finset.card_lt_card hproper
    have hdeg' : H.degree v < B.degree v := by
      simpa only [← SimpleGraph.card_neighborFinset_eq_degree] using hcard
    rw [hB v] at hdeg'
    omega
  have hsum := H.sum_degrees_eq_twice_card_edges
  have hsumU : (∑ v : V, H.degree v) = 2 * U.card := by
    simpa [SimpleGraph.edgeFinset, hEdgeSet] using hsum
  have hsum_le : (∑ v : V, H.degree v) ≤ 2 * Fintype.card V := by
    calc
      (∑ v : V, H.degree v) ≤ ∑ _v : V, 2 := Finset.sum_le_sum fun v _ => hdeg v
      _ = 2 * Fintype.card V := by simp [mul_comm]
  have hUleV : 2 * U.card ≤ 2 * Fintype.card V := by omega
  have hEdges := SnarkBounds.cubic_edge_count B (projectCubic_of_shared B hB)
  have hUleE : 3 * U.card ≤ 2 * B.edgeFinset.card := by omega
  have hEpos : 0 < B.edgeFinset.card := by
    obtain ⟨v⟩ := ‹Nonempty V›
    have hpos : 0 < (SimpleGraph.incident B v).card := by
      rw [SnarkBounds.incident_card_eq_neighborFinset,
        SimpleGraph.card_neighborFinset_eq_degree]
      rw [hB v]
      omega
    obtain ⟨e, he⟩ := Finset.card_pos.mp hpos
    exact Finset.card_pos.mpr ⟨e, (Finset.mem_filter.mp he).1⟩
  omega

end SnarkBounds.PrismSubstitution
