module

public import SnarkBounds.PrismSubstitution.Seeds
public import SnarkBounds.PetersenThreePole
public import SnarkBounds.PetersenAttainment
public import SnarkBounds.CyclicConnectivity
public import Cubic.Petersen.Basic

@[expose] public section


open Finset SimpleGraph

namespace SnarkBounds.PrismSubstitution

/-- The cap vertex of `cappedPetersen` corresponds to vertex `0` in the
standard Petersen labelling; the 3-pole vertices shift up by one. -/
def cappedPetersenLabel (x : Fin 10) : Fin 10 :=
  if h : x.val = 9 then 0 else ⟨x.val + 1, by omega⟩

def cappedPetersenLabelInv (x : Fin 10) : Fin 10 :=
  if h : x.val = 0 then 9 else ⟨x.val - 1, by omega⟩

def cappedPetersenLabelEquiv : Fin 10 ≃ Fin 10 where
  toFun := cappedPetersenLabel
  invFun := cappedPetersenLabelInv
  left_inv x := by fin_cases x <;> simp [cappedPetersenLabel, cappedPetersenLabelInv]
  right_inv x := by fin_cases x <;> simp [cappedPetersenLabel, cappedPetersenLabelInv]

/-- `cappedPetersen` is the same labelled Petersen graph after the cyclic
relabeling that sends its cap vertex `9` to vertex `0`. -/
def cappedPetersenIso : SnarkBounds.cappedPetersen ≃g SnarkBounds.petersenGraph where
  toEquiv := cappedPetersenLabelEquiv
  map_rel_iff' := by
    intro u v
    fin_cases u <;> fin_cases v <;> decide

theorem petersenGraph_cubic : SnarkBounds.petersenGraph.IsCubic := by
  intro v
  fin_cases v <;> decide

theorem petersenGraph_edge_count : SnarkBounds.petersenGraph.edgeFinset.card = 15 := by
  decide

theorem petersenGraph_egirth_eq_five : SnarkBounds.petersenGraph.egirth = 5 := by
  simpa [SnarkBounds.petersenGraph, Cubic.Petersen.graph,
    SnarkBounds.petersenEdgesList, Cubic.Petersen.petersenEdges] using
    Cubic.Petersen.egirth_eq_five

theorem petersenGraph_egirth_ge_five : (5 : ℕ∞) ≤ SnarkBounds.petersenGraph.egirth := by
  rw [petersenGraph_egirth_eq_five]

theorem petersenGraph_edgeBoundaryAtLeast_three :
    SnarkBounds.EdgeBoundaryAtLeast SnarkBounds.petersenGraph 3 := by
  intro X hX hXc
  let Y := SnarkBounds.mapFinsetEquiv cappedPetersenIso.symm.toEquiv X
  have hY : Y.Nonempty := by
    obtain ⟨x, hx⟩ := hX
    refine ⟨cappedPetersenIso.symm x, ?_⟩
    apply (SnarkBounds.mem_mapFinsetEquiv _ _ _).2
    change cappedPetersenIso (cappedPetersenIso.symm x) ∈ X
    rw [cappedPetersenIso.apply_symm_apply]
    exact hx
  have hYc : (Finset.univ \ Y).Nonempty := by
    obtain ⟨x, hx⟩ := hXc
    refine ⟨cappedPetersenIso.symm x, ?_⟩
    simp only [Finset.mem_sdiff, Finset.mem_univ, true_and]
    intro hy
    have hmem := (SnarkBounds.mem_mapFinsetEquiv _ _ _).mp hy
    change cappedPetersenIso (cappedPetersenIso.symm x) ∈ X at hmem
    rw [cappedPetersenIso.apply_symm_apply] at hmem
    exact (Finset.mem_sdiff.mp hx).2 hmem
  have hcap := SnarkBounds.cappedPetersen_three_edge_connected Y hY hYc
  have hcard := SnarkBounds.boundary_card_mapFinsetEquiv cappedPetersenIso.symm X
  simpa [Y] using hcap.trans_eq hcard

/-- The induced graph on the vertices left after deleting Petersen vertex `0`. -/
def petersenSurvivingGraph : SimpleGraph {v : Fin 10 // v ≠ 0} :=
  SnarkBounds.petersenGraph.induce {v : Fin 10 | v ≠ 0}

/-- The Petersen 3-pole labels are the surviving Petersen vertices shifted by
one, giving an explicit graph isomorphism to the graph after deleting `0`. -/
noncomputable def petersenPoleSurvivorEquiv : Fin 9 ≃ {v : Fin 10 // v ≠ 0} :=
  Equiv.ofBijective (fun x : Fin 9 => (⟨Fin.succ x, Fin.succ_ne_zero _⟩ : {v : Fin 10 // v ≠ 0}))
    ⟨(by
      intro x y h
      apply Fin.succ_injective 9
      exact congrArg Subtype.val h), by
      intro y
      obtain ⟨x, hx⟩ := Fin.exists_succ_eq.mpr y.property
      exact ⟨x, Subtype.ext hx⟩⟩

instance petersenSurvivingGraphDecidableAdj : DecidableRel petersenSurvivingGraph.Adj := by
  intro x y
  change Decidable (SnarkBounds.petersenGraph.Adj x.val y.val)
  infer_instance

noncomputable def petersenPoleSurvivorIso : SnarkBounds.petersenThreePole ≃g petersenSurvivingGraph where
  toEquiv := petersenPoleSurvivorEquiv
  map_rel_iff' := by
    intro x y
    fin_cases x <;> fin_cases y <;> decide

/-- A 5-cycle in the Petersen graph after deleting vertex `0`. -/
noncomputable def petersenSurvivingCycle5 : petersenSurvivingGraph.Walk
    (petersenPoleSurvivorIso.toHom 0) (petersenPoleSurvivorIso.toHom 0) :=
  SnarkBounds.petersenThreePoleCycle5.map petersenPoleSurvivorIso.toHom

theorem petersenSurvivingCycle5_isCycle : petersenSurvivingCycle5.IsCycle :=
  SnarkBounds.petersenThreePoleCycle5_isCycle.map petersenPoleSurvivorEquiv.injective

theorem petersenSurvivingCycle5_length : petersenSurvivingCycle5.length = 5 := by
  rw [petersenSurvivingCycle5, Walk.length_map]
  exact SnarkBounds.petersenThreePoleCycle5_length

/-- A row of the six canonical Petersen perfect matchings, with the same edge
set as `petersenM3List`. -/
def petersenSeedM3List : List (Sym2 (Fin 10)) :=
  [s(2, 3), s(4, 0), s(1, 6), s(7, 9), s(8, 5)]

/-- An optimal triple of Petersen matchings chosen to cover all three edges
at vertex `0`. -/
def petersenSeedFamily : MatchingFamily SnarkBounds.petersenGraph 3 := fun j =>
  if j = 0 then
    SnarkBounds.petersenPM SnarkBounds.petersenM0List (by decide)
  else if j = 1 then
    SnarkBounds.petersenPM SnarkBounds.petersenM1List (by decide)
  else
    SnarkBounds.petersenPM petersenSeedM3List (by decide)

theorem petersenSeedFamily_coveredBy :
    coveredBy SnarkBounds.petersenGraph 3 petersenSeedFamily = 12 := by
  decide +kernel

theorem petersenSeedFamily_optimal :
    coveredBy SnarkBounds.petersenGraph 3 petersenSeedFamily =
      maxCovered SnarkBounds.petersenGraph 3 := by
  let _ : Nonempty (Cubic.Matching.PerfectMatchingEdges SnarkBounds.petersenGraph) :=
    SnarkBounds.petersen_nonempty_perfectMatching
  rw [petersenSeedFamily_coveredBy, SnarkBounds.petersen_maxCovered_three]

theorem petersenSeedFamily_covers_vertex_zero :
    ∀ e : SnarkBounds.petersenGraph.edgeSet, (0 : Fin 10) ∈ e.val →
      ∃ j, e.val ∈ (petersenSeedFamily j).val := by
  decide +kernel

end SnarkBounds.PrismSubstitution
