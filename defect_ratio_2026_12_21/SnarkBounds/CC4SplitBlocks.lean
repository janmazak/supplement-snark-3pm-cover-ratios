module

public import SnarkBounds.CC4RefineTree

@[expose] public section

namespace SnarkBounds
open Finset SimpleGraph Cubic.Matching
open scoped Classical

variable {V : Type*} [Fintype V] [DecidableEq V]

private theorem block_nonempty {L : Finset (Finset V)} (a : ↥(cc4Blocks L)) :
    a.val.Nonempty := by
  obtain ⟨x, _, hx⟩ := mem_image.mp a.property
  rw [← hx]
  exact ⟨x, mem_filter.mpr ⟨mem_univ _, fun _ _ => Iff.rfl⟩⟩

private theorem block_exists (L : Finset (Finset V)) (x : V) :
    ∃ a : ↥(cc4Blocks L), x ∈ a.val :=
  ⟨⟨_, mem_image_of_mem (fun u => univ.filter fun v => ∀ X ∈ L, (u ∈ X ↔ v ∈ X))
    (mem_univ x)⟩, mem_filter.mpr ⟨mem_univ _, fun _ _ => Iff.rfl⟩⟩

private theorem block_eq {L : Finset (Finset V)} {a b : ↥(cc4Blocks L)}
    {x : V} (ha : x ∈ a.val) (hb : x ∈ b.val) : a = b :=
  by_contra fun h => Finset.disjoint_left.mp (cc4_blocks_disjoint _ _ h) ha hb

/-- Adding the shore Y refines a block by recording one more membership test. -/
private theorem refined_block (L : Finset (Finset V)) (Y : Finset V)
    (b : ↥(cc4Blocks (insert Y L))) :
    ∃ (a : ↥(cc4Blocks L)) (side : Prop), ∀ z, z ∈ b.val ↔ z ∈ a.val ∧ (z ∈ Y ↔ side) := by
  obtain ⟨x, _, hx⟩ := mem_image.mp b.property
  refine ⟨⟨_, mem_image_of_mem (fun u => univ.filter fun v => ∀ X ∈ L, (u ∈ X ↔ v ∈ X))
    (mem_univ x)⟩, x ∈ Y, fun z => ?_⟩
  rw [← hx]
  simp only [mem_filter, mem_univ, true_and]
  constructor
  · intro h
    exact ⟨fun X hX => h X (mem_insert_of_mem hX), (h Y (mem_insert_self _ _)).symm⟩
  · rintro ⟨h, hy⟩ X hX
    rcases mem_insert.mp hX with rfl | hX
    · exact hy.symm
    · exact h X hX

/-- Every old block other than i is contained in a single branch at i.
An edge between two such blocks stays in the same branch. -/
private theorem same_branch_side {L : Finset (Finset V)} (T : SimpleGraph ↥(cc4Blocks L))
    (ht : T.IsTree) (i : ↥(cc4Blocks L)) (Y : Finset V) (hr : CC4RespectsBranches T i Y)
    (a b : ↥(cc4Blocks L)) (ha : a ≠ i) (hb : b ≠ i) (hab : a = b ∨ T.Adj a b)
    (x y : V) (hx : x ∈ a.val) (hy : y ∈ b.val) : x ∈ Y ↔ y ∈ Y := by
  have hn := Finset.disjoint_left.mp (cc4_blocks_disjoint a i ha) hx
  obtain ⟨j, hj, hxj⟩ := cc4_branch_cover T ht i x hn
  obtain ⟨k, hk, hxk⟩ := mem_biUnion.mp hxj
  have eq := block_eq hxk hx
  subst k
  have ra : (T.deleteEdges {s(i,j)}).Reachable j a := (mem_filter.mp hk).2
  have rb : (T.deleteEdges {s(i,j)}).Reachable j b := by
    rcases hab with rfl | e
    · exact ra
    exact ra.trans (Adj.reachable (deleteEdges_adj.mpr ⟨e, by simp [ha, hb]⟩))
  have hyj : y ∈ cc4Branch T i j := mem_biUnion.mpr ⟨b, mem_filter.mpr ⟨mem_univ _, rb⟩, hy⟩
  rcases hr j hj with h | h
  · exact iff_of_true (h hxj) (h hyj)
  · exact iff_of_false (Finset.disjoint_left.mp h hxj) (Finset.disjoint_left.mp h hyj)

variable (G : SimpleGraph V) [DecidableRel G.Adj] (F : PerfectMatchingEdges G)

/-- Split the one block that Y separates. The new edge displays Y or
its complement. All other edges still display their original shores. -/
theorem cc4_split_node : CC4SplitNode G F := by
  intro L _ T ht i u hu v hv Y hY huy hvy hr
  let Q := cc4Blocks (insert Y L)
  choose f c spec using refined_block L Y
  have parent (a : ↥Q) {x : V} (hx : x ∈ a.val) := ((spec a x).mp hx).1
  have side (a : ↥Q) {x : V} (hx : x ∈ a.val) := ((spec a x).mp hx).2
  have above (x : V) (a : ↥(cc4Blocks L)) (hx : x ∈ a.val) :
      ∃ b : ↥Q, f b = a ∧ x ∈ b.val := by
    obtain ⟨b, hb⟩ := block_exists (insert Y L) x
    exact ⟨b, block_eq (parent b hb) hx, hb⟩
  have surj : Function.Surjective f := by
    intro a
    obtain ⟨x, hx⟩ := block_nonempty a
    obtain ⟨b, hb, _⟩ := above x a hx
    exact ⟨b, hb⟩
  have inj (a b : ↥Q) (e : f a = f b) (h : c a ↔ c b) : a = b := by
    apply Subtype.ext
    ext x
    rw [spec a, spec b, e, h]
  have same (a b : ↥Q) (ha : f a ≠ i) (hb : f b ≠ i) (e : f a = f b ∨ T.Adj (f a) (f b)) :
      c a ↔ c b := by
    obtain ⟨x, hx⟩ := block_nonempty a
    obtain ⟨y, hy⟩ := block_nonempty b
    exact (side a hx).symm.trans ((same_branch_side T ht.1 i Y hr _ _ ha hb e x y
      (parent a hx) (parent b hy)).trans (side b hy))
  obtain ⟨a, ha, hua⟩ := above u i hu
  obtain ⟨b, hb, hvb⟩ := above v i hv
  obtain ⟨U, tree, cuts⟩ := cc4_refine_tree T ht.1 i f c surj inj
    (fun p q e h => inj p q e (same p q h (e ▸ h) (Or.inl e)))
    ⟨a, ha, (side a hua).mp huy⟩ ⟨b, hb, mt (side b hvb).mpr hvy⟩
    (fun p q e hp hq => same p q hp hq (Or.inr e))
  refine ⟨U, tree, fun p q hpq => ?_⟩
  rcases cuts p q hpq with ⟨e, old⟩ | new
  · have eq : cc4Branch U p q = cc4Branch T (f p) (f q) := by
      ext x
      constructor
      · intro hx
        obtain ⟨r, hr', hxr⟩ := mem_biUnion.mp hx
        exact mem_biUnion.mpr ⟨f r, mem_filter.mpr
          ⟨mem_univ _, (old r).mp (mem_filter.mp hr').2⟩, parent r hxr⟩
      · intro hx
        obtain ⟨r, hr', hxr⟩ := mem_biUnion.mp hx
        obtain ⟨s, hs, hxs⟩ := above x r hxr
        subst r
        exact mem_biUnion.mpr ⟨s, mem_filter.mpr
          ⟨mem_univ _, (old s).mpr (mem_filter.mp hr').2⟩, hxs⟩
    rw [eq]
    exact ht.2 _ _ e
  · have mem (x : V) : x ∈ cc4Branch U p q ↔ (x ∈ Y ↔ c q) := by
      constructor
      · intro hx
        obtain ⟨r, hr', hxr⟩ := mem_biUnion.mp hx
        exact (side r hxr).trans ((new r).mp (mem_filter.mp hr').2)
      · intro h
        obtain ⟨r, hxr⟩ := block_exists (insert Y L) x
        exact mem_biUnion.mpr ⟨r, mem_filter.mpr
          ⟨mem_univ _, (new r).mpr ((side r hxr).symm.trans h)⟩, hxr⟩
    by_cases h : c q
    · rw [show cc4Branch U p q = Y by ext x; simp [mem, h]]
      exact hY
    · rw [show cc4Branch U p q = univ \ Y by ext x; simp [mem, h]]
      refine mem_filter.mpr ⟨mem_univ _, ?_⟩
      rw [G.edgeBoundary_compl]
      exact (mem_filter.mp hY).2

end SnarkBounds
