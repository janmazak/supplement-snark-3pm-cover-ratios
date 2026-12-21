module

public import SnarkBounds.GraphProperties
public import Cubic.Connectivity
public import Mathlib.Combinatorics.SimpleGraph.Girth
public import Cubic.Matching.External.Edmonds
public import Cubic.Basic

@[expose] public section


namespace SnarkBounds

set_option linter.unusedSectionVars false

open SimpleGraph Finset

variable {V W : Type*} [Fintype V] [DecidableEq V]
  [Fintype W] [DecidableEq W]

def mapEdgeFinset (e : V ≃ W) (M : Finset (Sym2 V)) : Finset (Sym2 W) :=
  M.map e.toEmbedding.sym2Map

omit [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W] in
lemma mem_sym2_map_equiv_iff (e : V ≃ W) (w : W) (x : Sym2 V) :
    w ∈ Sym2.map e x ↔ e.symm w ∈ x := by
  rw [Sym2.mem_map]
  constructor
  · rintro ⟨v, hv, hev⟩
    simpa [← hev] using hv
  · intro hw
    exact ⟨e.symm w, hw, e.apply_symm_apply w⟩

omit [Fintype V] [Fintype W] in
lemma mapEdgeFinset_filter (e : V ≃ W) (M : Finset (Sym2 V)) (w : W) :
    (mapEdgeFinset e M).filter (fun x => w ∈ x) =
      mapEdgeFinset e (M.filter (fun x => e.symm w ∈ x)) := by
  ext x
  simp only [mapEdgeFinset, mem_filter, mem_map]
  constructor
  · rintro ⟨⟨y, hy, rfl⟩, hw⟩
    exact ⟨y, ⟨hy, (mem_sym2_map_equiv_iff e w y).mp hw⟩, rfl⟩
  · rintro ⟨y, ⟨hy, hw⟩, rfl⟩
    exact ⟨⟨y, hy, rfl⟩, (mem_sym2_map_equiv_iff e w y).mpr hw⟩

omit [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W] in
lemma mapEdgeFinset_card (e : V ≃ W) (M : Finset (Sym2 V)) :
    (mapEdgeFinset e M).card = M.card := by
  exact card_map _

omit [DecidableEq V] [DecidableEq W] in
/-- A graph isomorphism maps the complete edge finset onto the complete edge
finset. This is the common transfer needed by degree, coverage-ratio, and defect
transport. -/
lemma mapEdgeFinset_edgeFinset
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (G' : SimpleGraph W) [DecidableRel G'.Adj]
    (e : G ≃g G') :
    mapEdgeFinset e.toEquiv G.edgeFinset = G'.edgeFinset := by
  ext x
  constructor
  · intro hx
    obtain ⟨y, hy, rfl⟩ := Finset.mem_map.mp hx
    rw [SimpleGraph.mem_edgeFinset]
    exact e.map_mem_edgeSet_iff.mpr ((SimpleGraph.mem_edgeFinset).mp hy)
  · intro hx
    let y := Sym2.map e.symm x
    have hy : y ∈ G.edgeFinset := by
      rw [SimpleGraph.mem_edgeFinset]
      have hx' : x ∈ G'.edgeSet := (SimpleGraph.mem_edgeFinset).mp hx
      simpa [y] using e.symm.map_mem_edgeSet_iff.mpr hx'
    refine Finset.mem_map.mpr ⟨y, hy, ?_⟩
    dsimp [y]
    induction x using Sym2.ind with
    | _ a b => simp

/-- Incident edges are transported bijectively by a graph isomorphism. -/
lemma incident_map_iso
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (G' : SimpleGraph W) [DecidableRel G'.Adj]
    (e : G ≃g G') (w : W) :
    SimpleGraph.incident G' w = mapEdgeFinset e.toEquiv (SimpleGraph.incident G (e.symm w)) := by
  unfold SimpleGraph.incident
  rw [← mapEdgeFinset_edgeFinset G G' e]
  exact mapEdgeFinset_filter e.toEquiv G.edgeFinset w

/-- Cubicity is invariant under graph isomorphism. -/
theorem isCubic_of_iso
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (G' : SimpleGraph W) [DecidableRel G'.Adj]
    (e : G ≃g G') (h : IsCubic G) : IsCubic G' := by
  intro w
  rw [incident_map_iso G G' e, mapEdgeFinset_card]
  exact h (e.symm w)

theorem isCubic_iff_of_iso
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (G' : SimpleGraph W) [DecidableRel G'.Adj]
    (e : G ≃g G') : IsCubic G ↔ IsCubic G' :=
  ⟨isCubic_of_iso G G' e, isCubic_of_iso G' G e.symm⟩

omit [DecidableEq V] [DecidableEq W] in
/-- Isomorphic finite graphs have the same number of edges. -/
lemma edgeFinset_card_eq_of_iso
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (G' : SimpleGraph W) [DecidableRel G'.Adj]
    (e : G ≃g G') : G.edgeFinset.card = G'.edgeFinset.card := by
  rw [← mapEdgeFinset_edgeFinset G G' e, mapEdgeFinset_card]

def mapPerfectMatching
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (G' : SimpleGraph W) [DecidableRel G'.Adj]
    (e : G ≃g G') (M : Cubic.Matching.PerfectMatchingEdges G) : Cubic.Matching.PerfectMatchingEdges G' := by
  refine ⟨mapEdgeFinset e.toEquiv M.val, ?_, ?_⟩
  · intro x hx
    obtain ⟨y, hy, rfl⟩ := Finset.mem_map.mp hx
    rw [SimpleGraph.mem_edgeFinset]
    exact e.map_mem_edgeSet_iff.mpr ((SimpleGraph.mem_edgeFinset).mp (M.property.1 hy))
  · intro w
    rw [mapEdgeFinset_filter, mapEdgeFinset_card]
    exact M.property.2 (e.symm w)

lemma mapPerfectMatching_val
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (G' : SimpleGraph W) [DecidableRel G'.Adj]
    (e : G ≃g G') (M : Cubic.Matching.PerfectMatchingEdges G) :
    (mapPerfectMatching G G' e M).val = mapEdgeFinset e.toEquiv M.val := rfl

omit [Fintype V] [Fintype W] in
lemma mapEdgeFinset_union (e : V ≃ W) (A B : Finset (Sym2 V)) :
    mapEdgeFinset e (A ∪ B) = mapEdgeFinset e A ∪ mapEdgeFinset e B := by
  unfold mapEdgeFinset
  apply Finset.map_union

lemma covered3Card_mapPerfectMatching
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (G' : SimpleGraph W) [DecidableRel G'.Adj]
    (e : G ≃g G') (M1 M2 M3 : Cubic.Matching.PerfectMatchingEdges G) :
    covered3Card G'
      (mapPerfectMatching G G' e M1)
      (mapPerfectMatching G G' e M2)
      (mapPerfectMatching G G' e M3) =
    covered3Card G M1 M2 M3 := by
  simp only [covered3Card, mapPerfectMatching_val, ← mapEdgeFinset_union,
    mapEdgeFinset_card]

theorem maxCovered_three_eq_of_iso
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (G' : SimpleGraph W) [DecidableRel G'.Adj]
    (e : G ≃g G') (k : Nat) :
    MaxCoveredThreeEq G k → MaxCoveredThreeEq G' k := by
  rintro ⟨M0, hmax⟩
  let M0' := mapPerfectMatching G G' e M0
  let _ : Nonempty (Cubic.Matching.PerfectMatchingEdges G) := ⟨M0⟩
  let _ : Nonempty (Cubic.Matching.PerfectMatchingEdges G') := ⟨M0'⟩
  refine ⟨M0', ?_⟩
  apply Nat.le_antisymm
  · apply maxCovered_three_le_of_all G' k
    intro M1 M2 M3
    have hle := covered3Card_le_maxCovered_three G
      (mapPerfectMatching G' G e.symm M1)
      (mapPerfectMatching G' G e.symm M2)
      (mapPerfectMatching G' G e.symm M3)
    rw [covered3Card_mapPerfectMatching] at hle
    simpa only [covered3Card, hmax] using hle
  · rw [← hmax]
    apply maxCovered_three_le_of_all G (maxCovered G' 3)
    intro M1 M2 M3
    have hle := covered3Card_le_maxCovered_three G'
      (mapPerfectMatching G G' e M1)
      (mapPerfectMatching G G' e M2)
      (mapPerfectMatching G G' e M3)
    rw [covered3Card_mapPerfectMatching] at hle
    simpa only [covered3Card] using hle

/-- The ratio statement used by all four interval theorems is invariant under
graph isomorphism. -/
theorem coverageRatioEq_of_iso
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (G' : SimpleGraph W) [DecidableRel G'.Adj]
    (e : G ≃g G') {p q : Nat} :
    CoverageRatioEq G p q → CoverageRatioEq G' p q := by
  rintro ⟨M0, hratio⟩
  let M0' := mapPerfectMatching G G' e M0
  let _ : Nonempty (Cubic.Matching.PerfectMatchingEdges G) := ⟨M0⟩
  let _ : Nonempty (Cubic.Matching.PerfectMatchingEdges G') := ⟨M0'⟩
  refine ⟨M0', ?_⟩
  have hmax : maxCovered G' 3 = maxCovered G 3 := by
    apply Nat.le_antisymm
    · apply maxCovered_three_le_of_all G' (maxCovered G 3)
      intro M1 M2 M3
      have h := covered3Card_le_maxCovered_three G
        (mapPerfectMatching G' G e.symm M1)
        (mapPerfectMatching G' G e.symm M2)
        (mapPerfectMatching G' G e.symm M3)
      rw [covered3Card_mapPerfectMatching] at h
      exact h
    · apply maxCovered_three_le_of_all G (maxCovered G' 3)
      intro M1 M2 M3
      have h := covered3Card_le_maxCovered_three G'
        (mapPerfectMatching G G' e M1)
        (mapPerfectMatching G G' e M2)
        (mapPerfectMatching G G' e M3)
      rw [covered3Card_mapPerfectMatching] at h
      exact h
  rw [hmax, ← edgeFinset_card_eq_of_iso G G' e]
  exact hratio

/-- Exact colouring defect is invariant under graph isomorphism. -/
theorem colouringDefectEq_of_iso
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (G' : SimpleGraph W) [DecidableRel G'.Adj]
    (e : G ≃g G') {d : Nat} :
    ColouringDefectEq G d → ColouringDefectEq G' d := by
  unfold ColouringDefectEq
  rw [← edgeFinset_card_eq_of_iso G G' e]
  exact maxCovered_three_eq_of_iso G G' e _

omit [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W] in
/-- Extended girth, and hence ordinary girth, is invariant under graph
isomorphism. The proof maps every cycle through the isomorphism and preserves
its length. -/
lemma egirth_eq_of_iso
    {G : SimpleGraph V} {G' : SimpleGraph W} (e : G ≃g G') :
    G.egirth = G'.egirth := by
  apply le_antisymm
  · rw [SimpleGraph.le_egirth]
    intro w p hp
    have h := (SimpleGraph.le_egirth (G := G)).mp (le_refl G.egirth)
      (e.symm w) (p.map e.symm.toHom) (hp.map e.symm.injective)
    simpa using h
  · rw [SimpleGraph.le_egirth]
    intro v p hp
    have h := (SimpleGraph.le_egirth (G := G')).mp (le_refl G'.egirth)
      (e v) (p.map e.toHom) (hp.map e.injective)
    simpa using h

omit [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W] in
theorem girth_eq_of_iso
    {G : SimpleGraph V} {G' : SimpleGraph W} (e : G ≃g G') :
    G.girth = G'.girth := by
  unfold SimpleGraph.girth
  rw [egirth_eq_of_iso e]

omit [Fintype V] [DecidableEq V] in
/-- Every exhibited cycle gives an upper bound on girth. This separates the
easy witness half of a girth equality from the construction-specific lower
bound excluding short cycles. -/
lemma girth_le_cycle_length
    {G : SimpleGraph V} {v : V} (p : G.Walk v v) (hp : p.IsCycle) :
    G.girth ≤ p.length := by
  have hegirth : G.egirth ≤ (p.length : ℕ∞) :=
    iInf_le_of_le v (iInf_le_of_le p (iInf_le_of_le hp (le_refl _)))
  have hnat := ENat.toNat_le_toNat hegirth (by simp)
  simpa [SimpleGraph.girth] using hnat

omit [Fintype V] [DecidableEq V] in
/-- To prove a finite girth lower bound it is enough to bound the length of
every cycle.  Constructor-specific girth developments can therefore expose
only a walk-projection theorem and leave the conversion to `girth` here. -/
theorem girth_lower_of_cycle_lengths
    {G : SimpleGraph V} (k : Nat)
    (hcyclic : ¬ G.IsAcyclic)
    (hcycles : ∀ (v : V) (p : G.Walk v v), p.IsCycle -> k ≤ p.length) :
    k ≤ G.girth := by
  have hegirth : (k : ℕ∞) ≤ G.egirth := by
    rw [SimpleGraph.le_egirth]
    intro v p hp
    exact_mod_cast hcycles v p hp
  exact_mod_cast ENat.toNat_le_toNat hegirth
    (SimpleGraph.egirth_eq_top.not.mpr hcyclic)

/-- Blocks met by a walk, ignoring their order.  This is the first common
layer of the short-cycle projection used by all four interval
constructions. -/
def walkVisitedBlocks {B : Type*} [DecidableEq B]
    (blockOf : V -> B) {G : SimpleGraph V} {u v : V} (p : G.Walk u v) :
    Finset B :=
  p.support.toFinset.image blockOf

omit [Fintype V] in
/-- Split a cycle-length proof into the local case (at most one visited
block) and the junction case (at least two visited blocks). -/
theorem cycle_length_lower_of_visitedBlocks
    {B : Type*} [DecidableEq B] (blockOf : V -> B)
    {G : SimpleGraph V} {v : V} (p : G.Walk v v) (k : Nat)
    (hlocal : (walkVisitedBlocks blockOf p).card <= 1 -> k <= p.length)
    (hjunction : 2 <= (walkVisitedBlocks blockOf p).card -> k <= p.length) :
    k <= p.length := by
  by_cases h : (walkVisitedBlocks blockOf p).card <= 1
  · exact hlocal h
  · exact hjunction (by omega)

lemma incident_card_eq_degree {W : Type*} [Fintype W] [DecidableEq W]
    (G : SimpleGraph W) [DecidableRel G.Adj] (w : W) :
    (SimpleGraph.incident G w).card = G.degree w := by
  have hinc : SimpleGraph.incident G w = G.incidenceFinset w := by
    ext edge
    induction edge using Sym2.ind with
    | h x y => simp [SimpleGraph.incident, SimpleGraph.mem_edgeFinset,
        SimpleGraph.mem_incidenceFinset, SimpleGraph.incidenceSet]
  rw [hinc, SimpleGraph.card_incidenceFinset_eq_degree]

omit [Fintype V] [DecidableEq V] in
theorem girth_eq_of_lower_of_cycle
    {G : SimpleGraph V} {v : V} {k : Nat}
    (hlower : k ≤ G.girth) (p : G.Walk v v) (hp : p.IsCycle)
    (hlen : p.length = k) : G.girth = k := by
  apply Nat.le_antisymm
  · simpa [hlen] using girth_le_cycle_length p hp
  · exact hlower
