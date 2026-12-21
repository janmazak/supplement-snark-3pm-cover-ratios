module

public import SnarkBounds.EdmondsAxiom
public import Cubic.Matching.External.Edmonds

@[expose] public section


namespace SnarkBounds

open Finset SimpleGraph

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Edges missed by both selected perfect matchings. This is the class `E_0`
in `prop:half-remainder-quotient` of the extended-results manuscript. -/
def pairUncovered
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (M1 M2 : Cubic.Matching.PerfectMatchingEdges G) : Finset (Sym2 V) :=
  G.edgeFinset \ (M1.val ∪ M2.val)

/-- Edges used by exactly one selected perfect matching. This is the class
`E_1` in `prop:half-remainder-quotient` of the extended-results manuscript. -/
def pairUsedOnce
    (M1 M2 : Finset (Sym2 V)) : Finset (Sym2 V) :=
  (M1 \ M2) ∪ (M2 \ M1)

/-- The vector `(1/2,1/4,0)` on the multiplicity classes `E_0,E_1,E_2`
from `prop:half-remainder-quotient` of the extended-results manuscript. It is zero
off the graph because `pairUncovered` and both matching edge sets lie in the
graph. -/
def halfRemainderVector
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (M1 M2 : Cubic.Matching.PerfectMatchingEdges G) (e : Sym2 V) : ℚ :=
  if e ∈ pairUncovered G M1 M2 then 1 / 2
  else if e ∈ pairUsedOnce M1.val M2.val then 1 / 4
  else 0

/-- The Edmonds-rounding paragraph at the end of
`prop:half-remainder-quotient` in the extended-results manuscript: if the displayed
half-remainder vector is a fractional perfect matching, a third perfect
matching covers at least half of the edges missed by the first two. -/
theorem half_remainder_rounding
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (M1 M2 : Cubic.Matching.PerfectMatchingEdges G)
    (hFrac : Cubic.Matching.IsFractionalPerfectMatching G (halfRemainderVector G M1 M2)) :
    ∃ M3 : Cubic.Matching.PerfectMatchingEdges G,
      2 * (pairUncovered G M1 M2 ∩ M3.val).card ≥
        (pairUncovered G M1 M2).card := by
  classical
  let E0 := pairUncovered G M1 M2
  let c : Sym2 V → ℚ := fun e => if e ∈ E0 then 1 else 0
  obtain ⟨M3, hObj, _hTight⟩ :=
    edmonds_weighted_rounding G (halfRemainderVector G M1 M2) hFrac c
  have hE0_sub : E0 ⊆ G.edgeFinset := by
    intro e he
    exact (Finset.mem_sdiff.mp he).1
  have hObjCard : objective c G M3 = ((E0 ∩ M3.val).card : ℚ) := by
    rw [objective]
    calc
      (∑ e ∈ M3.val, c e) = ∑ e ∈ M3.val, if e ∈ E0 then (1 : ℚ) else 0 := by
        apply Finset.sum_congr rfl
        intro e _
        rfl
      _ = ((M3.val ∩ E0).card : ℚ) := by
        rw [← Finset.sum_filter, Finset.filter_mem_eq_inter]
        simp
      _ = ((E0 ∩ M3.val).card : ℚ) := by rw [Finset.inter_comm]
  have hFracCard :
      (∑ e ∈ G.edgeFinset, c e * halfRemainderVector G M1 M2 e) =
        ((E0.card : ℚ) / 2) := by
    calc
      (∑ e ∈ G.edgeFinset, c e * halfRemainderVector G M1 M2 e) =
          ∑ e ∈ G.edgeFinset, if e ∈ E0 then (1 / 2 : ℚ) else 0 := by
        apply Finset.sum_congr rfl
        intro e _
        by_cases he : e ∈ E0
        · simp [c, E0, he, halfRemainderVector]
        · simp [c, he]
      _ = ∑ e ∈ E0, (1 / 2 : ℚ) := by
        rw [← Finset.sum_filter]
        have hFilter : G.edgeFinset.filter (fun e => e ∈ E0) = E0 := by
          apply Finset.Subset.antisymm
          · intro e he
            exact (Finset.mem_filter.mp he).2
          · intro e he
            exact Finset.mem_filter.mpr ⟨hE0_sub he, he⟩
        rw [hFilter]
      _ = (E0.card : ℚ) / 2 := by simp; ring
  rw [hObjCard, hFracCard] at hObj
  refine ⟨M3, ?_⟩
  change 2 * (E0 ∩ M3.val).card ≥ E0.card
  exact_mod_cast (show (2 : ℚ) * ((E0 ∩ M3.val).card : ℚ) ≥ E0.card by
    linarith)

/-- The numerical last sentence of `prop:half-remainder-quotient` in
the extended-results manuscript. The quotient characterization is needed only to
establish `hFrac`; once feasibility is known, this theorem supplies the third
matching and the `4/5` bound. -/
theorem half_remainder_four_fifths
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (M1 M2 : Cubic.Matching.PerfectMatchingEdges G)
    (hUnion : 5 * (M1.val ∪ M2.val).card ≥ 3 * G.edgeFinset.card)
    (hFrac : Cubic.Matching.IsFractionalPerfectMatching G (halfRemainderVector G M1 M2)) :
    ∃ M3 : Cubic.Matching.PerfectMatchingEdges G,
      5 * covered3Card G M1 M2 M3 ≥ 4 * G.edgeFinset.card := by
  classical
  obtain ⟨M3, hHalf⟩ := half_remainder_rounding G M1 M2 hFrac
  let U := M1.val ∪ M2.val
  let E0 := pairUncovered G M1 M2
  have hNew : M3.val \ U = E0 ∩ M3.val := by
    ext e
    constructor
    · intro he
      have he' := Finset.mem_sdiff.mp he
      exact Finset.mem_inter.mpr
        ⟨Finset.mem_sdiff.mpr ⟨M3.property.1 he'.1, he'.2⟩, he'.1⟩
    · intro he
      have he' := Finset.mem_inter.mp he
      exact Finset.mem_sdiff.mpr ⟨he'.2, (Finset.mem_sdiff.mp he'.1).2⟩
  have hTriple : U ∪ M3.val = U ∪ (M3.val \ U) := by
    ext e
    simp
  have hDisjoint : Disjoint U (M3.val \ U) := by
    rw [Finset.disjoint_left]
    intro e heU heDiff
    exact (Finset.mem_sdiff.mp heDiff).2 heU
  have hCard : covered3Card G M1 M2 M3 = U.card + (M3.val \ U).card := by
    rw [covered3Card, hTriple, Finset.card_union_of_disjoint hDisjoint]
  have hNewHalf : 2 * (M3.val \ U).card ≥ E0.card := by
    rw [hNew]
    simpa [E0] using hHalf
  have hUnion' : 5 * U.card ≥ 3 * G.edgeFinset.card := by
    simpa [U] using hUnion
  have hPartition : E0.card + U.card = G.edgeFinset.card := by
    have hUSub : U ⊆ G.edgeFinset := by
      exact Finset.union_subset M1.property.1 M2.property.1
    dsimp [E0, U, pairUncovered]
    exact Finset.card_sdiff_add_card_eq_card hUSub
  refine ⟨M3, ?_⟩
  rw [hCard]
  omega

end SnarkBounds
