module

public import Cubic.SmallCuts
public import Cubic.CyclicShore

@[expose] public section

/-!
# Minimum cyclic cuts in finite simple graphs

A minimum-cardinality cyclic cut of a finite simple cubic graph has pairwise vertex-disjoint
boundary edges (`SimpleGraph.minimum_cyclic_cut_independent`). Consequently a lower bound on the
boundaries of cyclic cuts reduces to a lower bound on the boundaries of independent cyclic cuts
(`SimpleGraph.cyclicallyAtLeast_iff_independent_cyclic_cuts`).

The multigraph counterpart is `Graph.minimum_cyclic_cut_matching` in `Cubic/Multigraph/MinimumCyclicCut.lean`.
-/

namespace SimpleGraph

open Finset

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Boundary edges are pairwise vertex-disjoint. -/
def IndependentEdges (E : Finset (Sym2 V)) : Prop :=
  ∀ e ∈ E, ∀ f ∈ E, e ≠ f → ∀ v, v ∈ e → v ∉ f

/-- A cyclic cut with minimum boundary cardinality among all cyclic cuts. -/
def IsMinimumCyclicCut (G : SimpleGraph V) [DecidableRel G.Adj]
    (X : Finset V) : Prop :=
  IsCyclicCut G X ∧
    ∀ Y, IsCyclicCut G Y → (edgeBoundary G X).card ≤ (edgeBoundary G Y).card

omit [Fintype V] [DecidableEq V] in
private theorem cyclicShore_mono_simple (G : SimpleGraph V)
    {X Y : Finset V} (hXY : X ⊆ Y) (hX : cyclicShore G X) :
    cyclicShore G Y := by
  intro hY
  apply hX
  exact hY.embedding (G.induceHomOfLE (Finset.coe_subset.mpr hXY))

private theorem isMinimumCyclicCut_compl_simple (G : SimpleGraph V)
    [DecidableRel G.Adj] (X : Finset V) (hX : IsMinimumCyclicCut G X) :
    IsMinimumCyclicCut G (univ \ X) := by
  refine ⟨isCyclicCut_compl G X hX.1, ?_⟩
  intro Y hY
  calc
    (edgeBoundary G (univ \ X)).card = (edgeBoundary G X).card := by
      rw [edgeBoundary_compl]
    _ ≤ (edgeBoundary G (univ \ Y)).card := hX.2 _ (isCyclicCut_compl G Y hY)
    _ = (edgeBoundary G Y).card := by rw [edgeBoundary_compl]

private theorem exists_isMinimumCyclicCut (G : SimpleGraph V)
    [DecidableRel G.Adj] (hcuts : ∃ X, IsCyclicCut G X) :
    ∃ X, IsMinimumCyclicCut G X := by
  classical
  let cuts : Finset (Finset V) :=
    Finset.univ.powerset.filter (fun X => IsCyclicCut G X)
  have hcuts_nonempty : cuts.Nonempty := by
    rcases hcuts with ⟨X, hX⟩
    exact ⟨X, Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.subset_univ X), hX⟩⟩
  let sizes : Finset Nat := cuts.image (fun X => (edgeBoundary G X).card)
  have hsizes_nonempty : sizes.Nonempty := by
    rcases hcuts_nonempty with ⟨X, hX⟩
    exact ⟨(edgeBoundary G X).card, Finset.mem_image.mpr ⟨X, hX, rfl⟩⟩
  let n := sizes.min' hsizes_nonempty
  have hn : n ∈ sizes := by
    simpa [n] using Finset.min'_mem sizes hsizes_nonempty
  obtain ⟨X, hX, hsize⟩ := Finset.mem_image.mp hn
  refine ⟨X, ?_⟩
  constructor
  · exact (Finset.mem_filter.mp hX).2
  · intro Y hY
    have hYcuts : Y ∈ cuts := by
      exact Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.subset_univ Y), hY⟩
    have hYsize : (edgeBoundary G Y).card ∈ sizes :=
      Finset.mem_image.mpr ⟨Y, hYcuts, rfl⟩
    have hmin : n ≤ (edgeBoundary G Y).card := by
      simpa [n] using Finset.min'_le sizes ((edgeBoundary G Y).card) hYsize
    rw [← hsize] at hmin
    exact hmin

private theorem minimumCut_no_pair_at_vertex (G : SimpleGraph V)
    [DecidableRel G.Adj] (hC : IsCubic G) (X : Finset V)
    (hmin : IsMinimumCyclicCut G X) (v : V) (hvX : v ∈ X)
    (e f : Sym2 V) (he : e ∈ edgeBoundary G X) (hf : f ∈ edgeBoundary G X)
    (hef : e ≠ f) (hve : v ∈ e) (hvf : v ∈ f) : False := by
  classical
  let d : Nat := ((edgeBoundary G X).filter (fun e => v ∈ e)).card
  have hd : 2 ≤ d := by
    have hpair : ({e, f} : Finset (Sym2 V)) ⊆
        (edgeBoundary G X).filter (fun g => v ∈ g) := by
      intro g hg
      simp only [Finset.mem_insert, Finset.mem_singleton] at hg
      rcases hg with rfl | rfl
      · exact Finset.mem_filter.mpr ⟨he, hve⟩
      · exact Finset.mem_filter.mpr ⟨hf, hvf⟩
    have hcard := Finset.card_le_card hpair
    simpa [d, Finset.card_pair hef] using hcard
  have hcount := edgeBoundary_erase_count G X v hvX
  have hsplit := boundary_incident_add_internal_neighbors G X v hvX
  have hdegree : G.degree v = 3 := hC v
  have hsplit' : d + (G.neighborFinset v ∩ X).card = 3 := by
    simpa [d, hdegree] using hsplit
  have hinner : (G.neighborFinset v ∩ X).card ≤ 1 := by omega
  let Y := X.erase v
  have hcycY : cyclicShore G Y := by
    simpa [Y] using cyclicShore_erase_of_internal_degree_le_one G X v
      hmin.1.2.2.1 hinner
  rcases hmin.1 with ⟨_, hcompNonempty, _, hcompCyclic⟩
  have hcompSubset : univ \ X ⊆ univ \ Y := by
    intro z hz
    rcases Finset.mem_sdiff.mp hz with ⟨_, hzX⟩
    refine Finset.mem_sdiff.mpr ⟨Finset.mem_univ z, ?_⟩
    intro hzY
    exact hzX (Finset.mem_of_mem_erase hzY)
  have hcompYNonempty : (univ \ Y).Nonempty := by
    rcases hcompNonempty with ⟨z, hz⟩
    exact ⟨z, hcompSubset hz⟩
  have hcompYCyclic : cyclicShore G (univ \ Y) :=
    cyclicShore_mono_simple G hcompSubset hcompCyclic
  have hYcut : IsCyclicCut G Y := by
    exact ⟨cyclicShore_nonempty G Y hcycY, hcompYNonempty, hcycY, hcompYCyclic⟩
  have hcount' : (edgeBoundary G Y).card + 2 * d =
      (edgeBoundary G X).card + G.degree v := by
    simpa [d, Y] using hcount
  have hstrict : (edgeBoundary G Y).card < (edgeBoundary G X).card := by omega
  have hminimal := hmin.2 Y hYcut
  omega

/-- In a finite simple cubic graph, every minimum cyclic cut is independent.

The connectedness hypothesis in the source lemma is unnecessary for its
vertex-moving proof, so this statement proves the stronger version. -/
theorem minimum_cyclic_cut_independent (G : SimpleGraph V)
    [DecidableRel G.Adj] (hC : IsCubic G) (X : Finset V)
    (hmin : IsMinimumCyclicCut G X) : IndependentEdges (edgeBoundary G X) := by
  classical
  intro e he f hf hef v hve
  by_contra hvf
  by_cases hvX : v ∈ X
  · exact minimumCut_no_pair_at_vertex G hC X hmin v hvX e f he hf hef hve hvf
  · let X' := univ \ X
    have hmin' : IsMinimumCyclicCut G X' := by
      simpa [X'] using isMinimumCyclicCut_compl_simple G X hmin
    have he' : e ∈ edgeBoundary G X' := by
      simpa [X', edgeBoundary_compl] using he
    have hf' : f ∈ edgeBoundary G X' := by
      simpa [X', edgeBoundary_compl] using hf
    have hvX' : v ∈ X' := by
      exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ v, hvX⟩
    exact minimumCut_no_pair_at_vertex G hC X' hmin' v hvX' e f he' hf' hef hve hvf

/-- Lower bounds for cyclic cuts reduce to lower bounds for independent cyclic cuts, in a finite
simple cubic graph. -/
theorem cyclicallyAtLeast_iff_independent_cyclic_cuts (G : SimpleGraph V)
    [DecidableRel G.Adj] (hC : IsCubic G) (k : Nat) :
    CyclicallyAtLeast G k ↔
      ∀ X, IsCyclicCut G X → IndependentEdges (edgeBoundary G X) →
        k ≤ (edgeBoundary G X).card := by
  constructor
  · intro h X hX _
    exact h X hX
  · intro h X hX
    by_cases hex : ∃ Y, IsCyclicCut G Y
    · obtain ⟨Y, hmin⟩ := exists_isMinimumCyclicCut G hex
      have hind := minimum_cyclic_cut_independent G hC Y hmin
      have hYbound := h Y hmin.1 hind
      exact le_trans hYbound (hmin.2 X hX)
    · exact False.elim (hex ⟨X, hX⟩)

end SimpleGraph
