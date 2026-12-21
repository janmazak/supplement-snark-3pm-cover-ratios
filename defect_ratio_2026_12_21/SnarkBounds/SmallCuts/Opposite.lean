module

public import SnarkBounds.SmallCuts.Model
public import SnarkBounds.SmallCuts.Variation
public import SnarkBounds.SmallCuts.WalkCounts

@[expose] public section

open Finset SimpleGraph

namespace SnarkBounds

private theorem card_filter_comp_equiv {α : Type*} [Fintype α] (e : Equiv.Perm α)
    (p : α → Prop) [DecidablePred p] :
    (Finset.univ.filter fun a => p (e a)).card = (Finset.univ.filter p).card := by
  classical
  apply Finset.card_bij (fun a _ => e a)
  · intro a ha
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha ⊢
    exact ha
  · intro a ha b hb hab
    exact e.injective hab
  · intro b hb
    refine ⟨e.symm b, ?_, e.apply_symm_apply b⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hb ⊢
    simpa using hb

/-- If two blocks lie on opposite sides of a vertex cut, the cut has at least
`2*m` edges. The connector paths in either direction around the circular
composition account for the two contributions. -/
theorem smallCut_opposite_intact_le_boundary {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {n m : ℕ}
    (D : SmallCutComposition G n m) (P : SmallCutConnectorPaths D)
    (S : Finset V) {i j : Fin (n+1)}
    (hi : ∀ v, D.blockOf v = i → v ∉ S)
    (hj : ∀ v, D.blockOf v = j → v ∈ S) :
    2*m ≤ (SimpleGraph.edgeBoundary G S).card := by
  classical
  let f : Fin (n+1) → ℕ := fun k => (Finset.univ.filter fun a : Fin m => D.left k a ∈ S).card
  let g : Fin (n+1) → ℕ := fun k =>
    (Finset.univ.filter fun a : Fin m => D.right k (P.rightIndex k a) ∈ S).card
  let w : Fin (n+1) → ℕ := fun k =>
    ((D.links k ∪ D.junctions k) ∩ SimpleGraph.edgeBoundary G S).card
  let B : Finset (Sym2 V) := SimpleGraph.edgeBoundary G S
  let C : Fin (n+1) → Finset (Sym2 V) := fun k =>
    (D.links k ∪ D.junctions k) ∩ B
  have hz : ∃ k, f k = 0 := by
    refine ⟨i, ?_⟩
    simp only [f, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro a _
    exact hi (D.left i a) (D.left_block i a)
  have hm : ∃ k, f k = m := by
    refine ⟨j, ?_⟩
    simp only [f]
    have hall : (Finset.univ.filter fun a : Fin m => D.left j a ∈ S) = Finset.univ := by
      ext a
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · intro _
        trivial
      · intro _
        exact hj (D.left j a) (D.left_block j a)
    rw [hall, Finset.card_fin]
  have hpath (k : Fin (n+1)) :
      f k ≤ g k + (D.links k ∩ B).card ∧
      g k ≤ f k + (D.links k ∩ B).card := by
    have h := smallCut_walk_endpoint_counts G S
      (fun a : Fin m => D.left k a)
      (fun a => D.right k (P.rightIndex k a))
      (fun a => (P.path k a).val)
      (P.disjoint k)
      (D.links k ∩ B)
      (by
        intro a e he hb
        exact Finset.mem_inter.mpr ⟨P.edge_in_links k a e he, hb⟩)
    constructor
    · simpa [f, g, B] using h.2
    · simpa [f, g, B] using h.1
  have hjunction (k : Fin (n+1)) :
      f (k + 1) ≤ g k + (D.junctions k ∩ B).card ∧
      g k ≤ f (k + 1) + (D.junctions k ∩ B).card := by
    let q (a : Fin m) := (D.junction_adj k (P.rightIndex k a)).toWalk
    have hdisj : ∀ ⦃a b⦄, a ≠ b →
        Disjoint (q a).edges.toFinset (q b).edges.toFinset := by
      intro a b hab
      apply Finset.disjoint_left.mpr
      intro e hea heb
      have hea' : e = D.junctionEdge (k, P.rightIndex k a) := by
        simpa [q, SimpleGraph.Walk.edges, SimpleGraph.Adj.toWalk,
          SmallCutComposition.junctionEdge] using hea
      have heb' : e = D.junctionEdge (k, P.rightIndex k b) := by
        simpa [q, SimpleGraph.Walk.edges, SimpleGraph.Adj.toWalk,
          SmallCutComposition.junctionEdge] using heb
      have heq : D.junctionEdge (k, P.rightIndex k a) =
          D.junctionEdge (k, P.rightIndex k b) := hea'.symm.trans heb'
      have hpair := D.junction_injective heq
      have hsecond : P.rightIndex k a = P.rightIndex k b := congrArg Prod.snd hpair
      exact hab ((P.rightIndex k).injective hsecond)
    have h := smallCut_walk_endpoint_counts G S
      (fun a : Fin m => D.right k (P.rightIndex k a))
      (fun a => D.left (k + 1) (P.rightIndex k a))
      q hdisj (D.junctions k ∩ B)
      (by
        intro a e he hb
        have he' : e = D.junctionEdge (k, P.rightIndex k a) := by
          simpa [q, SimpleGraph.Walk.edges, SimpleGraph.Adj.toWalk,
            SmallCutComposition.junctionEdge] using he
        rw [he']
        have hb' : D.junctionEdge (k, P.rightIndex k a) ∈ B := by
          simpa [B] using (he' ▸ hb)
        exact Finset.mem_inter.mpr ⟨
          Finset.mem_image.mpr ⟨P.rightIndex k a, Finset.mem_univ _, rfl⟩, hb'⟩)
    have hperm : (Finset.univ.filter fun a : Fin m => D.left (k + 1) (P.rightIndex k a) ∈ S).card =
        f (k + 1) := by
      simpa [f] using card_filter_comp_equiv (P.rightIndex k)
        (fun a : Fin m => D.left (k + 1) a ∈ S)
    constructor
    · rw [← hperm]
      simpa [g, q, B] using h.1
    · rw [← hperm]
      simpa [g, q, B] using h.2
  have hlocalDisj (k : Fin (n+1)) :
      Disjoint (D.links k ∩ B) (D.junctions k ∩ B) := by
    apply Finset.disjoint_of_subset_left (by intro e he; exact (Finset.mem_inter.mp he).1)
    exact Finset.disjoint_of_subset_right (by intro e he; exact (Finset.mem_inter.mp he).1)
      (D.disjoint_links_junctions k k)
  have hcharge (k : Fin (n+1)) :
      (D.links k ∩ B).card + (D.junctions k ∩ B).card = w k := by
    calc
      (D.links k ∩ B).card + (D.junctions k ∩ B).card =
          ((D.links k ∩ B) ∪ (D.junctions k ∩ B)).card :=
        (Finset.card_union_of_disjoint (hlocalDisj k)).symm
      _ = w k := by simp [w, B, Finset.union_inter_distrib_right]
  have hvar : 2*m ≤ ∑ k, w k := by
    apply smallCut_cyclic_variation f w
    · intro k
      rcases hpath k with ⟨h₁, h₂⟩
      rcases hjunction k with ⟨h₃, h₄⟩
      rw [← hcharge k]
      omega
    · intro k
      rcases hpath k with ⟨h₁, h₂⟩
      rcases hjunction k with ⟨h₃, h₄⟩
      rw [← hcharge k]
      omega
    · exact hz
    · exact hm
  have hdisj : ((Finset.univ : Finset (Fin (n+1))) : Set (Fin (n+1))).PairwiseDisjoint C := by
    intro a _ b _ hab
    have hbase : Disjoint (D.links a ∪ D.junctions a) (D.links b ∪ D.junctions b) := by
      refine Finset.disjoint_union_left.mpr ⟨?_, ?_⟩
      · exact Finset.disjoint_union_right.mpr
          ⟨D.disjoint_links hab, D.disjoint_links_junctions a b⟩
      · exact Finset.disjoint_union_right.mpr
          ⟨(D.disjoint_links_junctions b a).symm, D.disjoint_junctions hab⟩
    apply Finset.disjoint_of_subset_left (by intro e he; exact (Finset.mem_inter.mp he).1)
    exact Finset.disjoint_of_subset_right (by intro e he; exact (Finset.mem_inter.mp he).1) hbase
  have hsubset : (Finset.univ.biUnion C) ⊆ B := by
    intro e he
    obtain ⟨k, _, he⟩ := Finset.mem_biUnion.mp he
    exact (Finset.mem_inter.mp he).2
  have htotal : (∑ k, w k) ≤ B.card := by
    have hcard := Finset.card_biUnion hdisj
    have hbound : (Finset.univ.biUnion C).card ≤ B.card := Finset.card_le_card hsubset
    rw [hcard] at hbound
    have hsum : (∑ k ∈ (Finset.univ : Finset (Fin (n+1))), (C k).card) = ∑ k, w k := by
      apply Finset.sum_congr rfl
      intro k hk
      calc
        (C k).card = (D.links k ∩ B).card + (D.junctions k ∩ B).card := by
          change ((D.links k ∪ D.junctions k) ∩ B).card = _
          rw [Finset.union_inter_distrib_right,
            Finset.card_union_of_disjoint (hlocalDisj k)]
        _ = w k := hcharge k
    rw [hsum] at hbound
    exact hbound
  calc
    2*m ≤ ∑ k, w k := hvar
    _ ≤ B.card := htotal
    _ = (SimpleGraph.edgeBoundary G S).card := rfl

end SnarkBounds
