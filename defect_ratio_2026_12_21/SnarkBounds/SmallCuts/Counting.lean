module

public import SnarkBounds.SmallCuts.Model
public import SnarkBounds.SmallCuts.SplitBlock

@[expose] public section

open Finset SimpleGraph

namespace SnarkBounds.SmallCutComposition

variable {V : Type*} {G : SimpleGraph V} {n m : ℕ}

/-- Indices of the blocks having vertices on both sides of a cut. -/
noncomputable def splitBlocks (D : SmallCutComposition G n m) (S : Finset V) :
    Finset (Fin (n + 1)) := by
  classical
  exact univ.filter (fun i =>
    ∃ u v, D.blockOf u = i ∧ D.blockOf v = i ∧ u ∈ S ∧ v ∉ S)

@[simp] lemma mem_splitBlocks (D : SmallCutComposition G n m) (S : Finset V)
    (i : Fin (n + 1)) :
    i ∈ D.splitBlocks S ↔
      ∃ u v, D.blockOf u = i ∧ D.blockOf v = i ∧ u ∈ S ∧ v ∉ S := by
  classical
  simp [splitBlocks]

lemma splitBlocks_compl [Fintype V] [DecidableEq V]
    (D : SmallCutComposition G n m) (S : Finset V) :
    D.splitBlocks (univ \ S) = D.splitBlocks S := by
  classical
  ext i
  simp only [mem_splitBlocks, mem_sdiff, mem_univ, true_and, not_not]
  constructor
  · rintro ⟨u, v, hu, hv, huS, hvS⟩
    exact ⟨v, u, hv, hu, hvS, huS⟩
  · rintro ⟨u, v, hu, hv, huS, hvS⟩
    exact ⟨v, u, hv, hu, hvS, huS⟩

lemma intact_in_or_out (D : SmallCutComposition G n m) (S : Finset V)
    (i : Fin (n + 1)) (hi : i ∉ D.splitBlocks S) :
    (∀ v, D.blockOf v = i → v ∈ S) ∨ (∀ v, D.blockOf v = i → v ∉ S) := by
  classical
  by_cases h : ∃ v, D.blockOf v = i ∧ v ∈ S
  · obtain ⟨u, hu, huS⟩ := h
    refine Or.inl (fun v hv => ?_)
    by_contra hvS
    exact hi ((D.mem_splitBlocks S i).mpr ⟨u, v, hu, hv, huS, hvS⟩)
  · exact Or.inr (fun v hv hvS => h ⟨v, hv, hvS⟩)

/-- Each split block supplies two distinct links of the ambient cut. -/
theorem two_mul_splitBlocks_le_boundary [Fintype V] [DecidableEq V]
    [DecidableRel G.Adj] (D : SmallCutComposition G n m) (S : Finset V)
    (hconn : ∀ i, (D.blockGraph i).Connected)
    (hbridge : ∀ i, (D.blockGraph i).IsBridgeless) :
    2 * (D.splitBlocks S).card ≤ (G.edgeBoundary S).card := by
  classical
  let E := fun i => D.links i ∩ G.edgeBoundary S
  have htwo : ∀ i ∈ D.splitBlocks S, 2 ≤ (E i).card := by
    intro i hi
    let : DecidableRel (D.blockGraph i).Adj := Classical.decRel _
    have hb : (D.blockGraph i).HasNoBridge := fun e he =>
      hbridge i e (SimpleGraph.mem_edgeFinset.mp he)
    obtain ⟨u, v, hu, hv, huS, hvS⟩ := (D.mem_splitBlocks S i).mp hi
    refine smallCut_split_block_ge_two (D.blockGraph i) (Function.Embedding.subtype _)
      (hconn i) hb S (E i) ⟨⟨u, hu⟩, ⟨v, hv⟩, huS, hvS⟩ ?_
    intro x y hxy hx hy
    change (G.deleteEdges (Set.range D.junctionEdge)).Adj x.val y.val at hxy
    rw [SimpleGraph.deleteEdges_adj] at hxy
    exact mem_inter.mpr
      ⟨(D.mem_links_mk i x.val y.val).mpr ⟨hxy.1, hxy.2, x.property, y.property⟩,
       (pair_mem_boundary_iff_adj G S x.val y.val).mpr ⟨hxy.1, Or.inl ⟨hx, hy⟩⟩⟩
  have hdis : (D.splitBlocks S : Set (Fin (n + 1))).PairwiseDisjoint E := by
    intro i _ j _ hij
    exact (D.disjoint_links hij).mono inter_subset_left inter_subset_left
  have hsub : (D.splitBlocks S).biUnion E ⊆ G.edgeBoundary S := by
    intro e he
    obtain ⟨i, _, hi⟩ := mem_biUnion.mp he
    exact (mem_inter.mp hi).2
  calc
    2 * (D.splitBlocks S).card = ∑ i ∈ D.splitBlocks S, 2 := by simp [Nat.mul_comm]
    _ ≤ ∑ i ∈ D.splitBlocks S, (E i).card := sum_le_sum htwo
    _ = ((D.splitBlocks S).biUnion E).card := (card_biUnion hdis).symm
    _ ≤ (G.edgeBoundary S).card := card_le_card hsub

end SnarkBounds.SmallCutComposition
