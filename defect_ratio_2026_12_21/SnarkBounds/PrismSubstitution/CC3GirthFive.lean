module

public import SnarkBounds.PrismSubstitution.Interval
public import SnarkBounds.PrismSubstitution.Girth
public import SnarkBounds.PrismSubstitution.HeawoodSeed
public import SnarkBounds.PrismSubstitution.PetersenSeed

@[expose] public section

namespace SnarkBounds.PrismSubstitution

/-- The ratio `p / q` is attained at girth 5 and cyclic connectivity 3
above order `N`. -/
def CC3GirthFiveRealizationAbove (p q N : ℕ) : Prop :=
  ∃ (W : Type) (f : Fintype W) (e : DecidableEq W)
    (G : SimpleGraph W) (adj : DecidableRel G.Adj),
    letI := f
    letI := e
    letI := adj
    N < Fintype.card W ∧ G.IsCubic ∧ G.CyclicallyExactly 3 ∧
      G.girth = 5 ∧ CoverageRatioEq G p q

/-- Girth-five interval at cyclic connectivity 3 (`thm:cc3interval` of `defect_ratio.tex`), including its girth clause. The colourable
seed is the Heawood graph, as in the paper. -/
theorem cc3_petersen_interval_girth_five (p q : ℕ) (hlo : 4 * q ≤ 5 * p)
    (hlt : p < q) (N : ℕ) : CC3GirthFiveRealizationAbove p q N := by
  classical
  have hlo' : q * maxCovered petersenGraph 3 ≤ p * petersenGraph.edgeFinset.card := by
    rw [petersen_maxCovered_three, petersenGraph_edge_count]
    omega
  obtain ⟨a, b, ha, G, adj, D, hjoin, hN, hCub, hCC, hRatio⟩ :=
    interpolation_with_triples petersenGraph heawoodGraph petersenGraph_cubic
      heawoodGraph_cubic petersenGraph_edgeBoundaryAtLeast_three
      heawoodGraph_edgeBoundaryAtLeast_three 0 0 petersenSeedFamily heawoodFamily
      petersenSeedFamily_optimal petersenSeedFamily_covers_vertex_zero heawoodFamily_optimal
      heawoodFamily_covers_vertex_zero heawoodGraph_colouringDefect p q hlt hlo' N
  let I := Fin (2 * a) ⊕ Fin (2 * b)
  let V : I → Type := mixedTypes (Fin 10) (Fin 14)
  let _ : ∀ i, Fintype (V i) := fun
    | .inl _ => inferInstanceAs (Fintype (Fin 10))
    | .inr _ => inferInstanceAs (Fintype (Fin 14))
  let _ : ∀ i, DecidableEq (V i) := fun
    | .inl _ => inferInstanceAs (DecidableEq (Fin 10))
    | .inr _ => inferInstanceAs (DecidableEq (Fin 14))
  let _ : DecidableRel G.Adj := adj
  have hlocal : ∀ i : I, (5 : ℕ∞) ≤ (mixedGraphs petersenGraph heawoodGraph i).egirth := by
    intro i
    cases i with
    | inl _ => exact petersenGraph_egirth_ge_five
    | inr _ => exact heawoodGraph_egirth_ge_five
  have hdistinct (i : I) : Function.Injective (fun c => D.join c i) := by
    rw [hjoin]
    intro c c' h
    exact prismJoin_injective (by omega) (finSumFinEquiv i) (finSumFinEquiv.symm.injective h)
  let i : I := .inl ⟨0, by omega⟩
  have hgirth := D.girth_eq_five hdistinct hlocal i petersenSurvivingCycle5
    petersenSurvivingCycle5_isCycle petersenSurvivingCycle5_length
  exact ⟨_, inferInstance, inferInstance, G, adj, hN, hCub, hCC, hgirth, hRatio⟩

end SnarkBounds.PrismSubstitution
