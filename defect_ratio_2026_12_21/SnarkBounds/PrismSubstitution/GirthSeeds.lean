module

public import SnarkBounds.CC4SevenAssembly
public import SnarkBounds.PrismSubstitution.Seeds
public import SnarkBounds.Conjectures
public import Cubic.SmallCuts

@[expose] public section

open Finset SimpleGraph

namespace SnarkBounds.PrismSubstitution

/-- The length-two all-neutral word used as the colourable seed in the
girth-five substitution argument. -/
def neutralSeedWord : Fin 2 → CC4SevenLetter := fun _ => .N

/-- The circular composition of two copies of the neutral four-pole. -/
def neutralSeedGraph : SimpleGraph (FourPoleWordVertex cc4SevenPole neutralSeedWord) :=
  fourPoleCircularGraph cc4SevenPole neutralSeedWord

instance neutralSeedGraphDecidableAdj : DecidableRel neutralSeedGraph.Adj :=
  fourPoleCircularGraphDecidableAdj cc4SevenPole neutralSeedWord

private theorem neutralSeed_graph_facts :
    IsCubic neutralSeedGraph ∧ 5 ≤ neutralSeedGraph.girth ∧
      SimpleGraph.CyclicallyAtLeast neutralSeedGraph 4 := by
  have h := cc4Seven_closure cc4SevenOpenQCutAdmissible_proved (n := 2) (by omega)
    neutralSeedWord
  simpa [neutralSeedGraph] using h

/-- The neutral seed has at least three edges in every nontrivial cut. -/
theorem neutralSeed_edgeBoundaryAtLeast :
    EdgeBoundaryAtLeast neutralSeedGraph 3 := by
  have hCubic : neutralSeedGraph.IsCubic := by
    intro v
    rw [← SimpleGraph.card_neighborFinset_eq_degree,
      ← SnarkBounds.incident_card_eq_neighborFinset]
    exact neutralSeed_graph_facts.1 v
  apply (SimpleGraph.edgeBoundaryAtLeast_iff_cyclicallyAtLeast_of_le_three
    neutralSeedGraph hCubic 3 (by omega)).2
  intro X hcut
  have hfour := neutralSeed_graph_facts.2.2 X hcut
  omega

/-- Defect zero for the neutral seed, from the two-letter transfer theorem. -/
theorem neutralSeed_defect_zero : ColouringDefectEq neutralSeedGraph 0 := by
  have h := cc4Seven_transfer 2 (by omega) neutralSeedWord
  have hdef := h.2.1
  simpa [neutralSeedGraph, neutralSeedWord, cc4SevenQCount, cc4SevenNCount] using hdef

/-- The colouring defect function also evaluates to zero on the neutral seed. -/
theorem neutralSeed_colouringDefect_zero : colouringDefect neutralSeedGraph = 0 := by
  rcases neutralSeed_defect_zero with ⟨_, hmax⟩
  simp [colouringDefect, hmax]

/-- The extended girth of the neutral seed is at least five. -/
theorem neutralSeed_egirth_ge_five : (5 : ℕ∞) ≤ neutralSeedGraph.egirth := by
  have h5 : (5 : ℕ∞) ≤ (neutralSeedGraph.girth : ℕ∞) := by
    exact_mod_cast neutralSeed_graph_facts.2.1
  exact h5.trans (SimpleGraph.natCast_girth_le_egirth (G := neutralSeedGraph))

/-- An optimal triple of perfect matchings covers every edge of the neutral
seed. In particular, it covers all three edges at any chosen vertex. -/
theorem neutralSeed_optimal_triple_covers_all :
    ∃ M : MatchingFamily neutralSeedGraph 3,
      coveredBy neutralSeedGraph 3 M = maxCovered neutralSeedGraph 3 ∧
        ∀ e : neutralSeedGraph.edgeSet, ∀ v, v ∈ e.val →
          ∃ j, e.val ∈ (M j).val := by
  classical
  have hdef : ∃ (_ : Cubic.Matching.PerfectMatchingEdges neutralSeedGraph),
      maxCovered neutralSeedGraph 3 = neutralSeedGraph.edgeFinset.card := by
    simpa [ColouringDefectEq, MaxCoveredThreeEq] using neutralSeed_defect_zero
  obtain ⟨M₀, hmax⟩ := hdef
  let _ : Nonempty (Cubic.Matching.PerfectMatchingEdges neutralSeedGraph) := ⟨M₀⟩
  obtain ⟨M, hM⟩ := Finset.exists_mem_eq_sup
    (Finset.univ : Finset (MatchingFamily neutralSeedGraph 3)) Finset.univ_nonempty
    (fun M => coveredBy neutralSeedGraph 3 M)
  have hopt : coveredBy neutralSeedGraph 3 M = maxCovered neutralSeedGraph 3 := by
    change coveredBy neutralSeedGraph 3 M =
      Finset.univ.sup (fun M : MatchingFamily neutralSeedGraph 3 =>
        coveredBy neutralSeedGraph 3 M)
    exact hM.2.symm
  refine ⟨M, hopt, ?_⟩
  intro e v hv
  have hsub : familyUnion neutralSeedGraph 3 M ⊆ neutralSeedGraph.edgeFinset := by
    intro f hf
    simp only [familyUnion, Finset.mem_biUnion, Finset.mem_univ, true_and] at hf
    obtain ⟨j, hj⟩ := hf
    exact (M j).property.1 hj
  have hcard : (familyUnion neutralSeedGraph 3 M).card = neutralSeedGraph.edgeFinset.card := by
    have hmax' := hmax
    change maxCovered neutralSeedGraph 3 = neutralSeedGraph.edgeFinset.card at hmax'
    calc
      (familyUnion neutralSeedGraph 3 M).card = coveredBy neutralSeedGraph 3 M := rfl
      _ = maxCovered neutralSeedGraph 3 := hopt
      _ = neutralSeedGraph.edgeFinset.card := hmax'
  have hEq : familyUnion neutralSeedGraph 3 M = neutralSeedGraph.edgeFinset :=
    Finset.eq_of_subset_of_card_le hsub (by omega)
  have heU : e.val ∈ familyUnion neutralSeedGraph 3 M := by
    rw [hEq]
    exact SimpleGraph.mem_edgeFinset.mpr e.property
  simp only [familyUnion, Finset.mem_biUnion, Finset.mem_univ, true_and] at heU
  exact heU

/-- The neutral seed satisfies all local hypotheses used for cyclic
connectivity at least four, girth five, and the zero-defect substitution. -/
theorem neutralSeed_properties :
    IsCubic neutralSeedGraph ∧ EdgeBoundaryAtLeast neutralSeedGraph 3 ∧
      (5 : ℕ∞) ≤ neutralSeedGraph.egirth ∧ colouringDefect neutralSeedGraph = 0 ∧
      ∃ (v : FourPoleWordVertex cc4SevenPole neutralSeedWord)
        (M : MatchingFamily neutralSeedGraph 3),
        coveredBy neutralSeedGraph 3 M = maxCovered neutralSeedGraph 3 ∧
          ∀ e : neutralSeedGraph.edgeSet, v ∈ e.val → ∃ j, e.val ∈ (M j).val := by
  refine ⟨neutralSeed_graph_facts.1, neutralSeed_edgeBoundaryAtLeast,
    neutralSeed_egirth_ge_five, neutralSeed_colouringDefect_zero, ?_⟩
  obtain ⟨M, hM, hcover⟩ := neutralSeed_optimal_triple_covers_all
  exact ⟨⟨⟨0, by decide⟩, (0 : Fin 8)⟩, M, hM, fun e hv => hcover e _ hv⟩

end SnarkBounds.PrismSubstitution
