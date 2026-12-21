module

public import SnarkBounds.CC4RegionTree

@[expose] public section

namespace SnarkBounds

open Finset SimpleGraph Cubic.Matching
open scoped Classical

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Distinct block labels are disjoint, since they are equivalence classes of
vertices with the same membership in every shore. -/
theorem cc4_blocks_disjoint {L : Finset (Finset V)}
    (i j : ↥(cc4Blocks L)) (hij : i ≠ j) : Disjoint i.val j.val := by
  by_contra hdis
  obtain ⟨x, hxi, hxj⟩ := Finset.not_disjoint_iff.mp hdis
  obtain ⟨a, ha, hia⟩ := mem_image.mp i.property
  obtain ⟨b, hb, hjb⟩ := mem_image.mp j.property
  have hax : ∀ X ∈ L, (a ∈ X ↔ x ∈ X) := by
    have : x ∈ univ.filter (fun v => ∀ X ∈ L, (a ∈ X ↔ v ∈ X)) := by
      simpa only [hia] using hxi
    exact (mem_filter.mp this).2
  have hbx : ∀ X ∈ L, (b ∈ X ↔ x ∈ X) := by
    have : x ∈ univ.filter (fun v => ∀ X ∈ L, (b ∈ X ↔ v ∈ X)) := by
      simpa only [hjb] using hxj
    exact (mem_filter.mp this).2
  apply hij
  apply Subtype.ext
  apply Finset.ext
  intro y
  rw [← hia, ← hjb]
  simp only [mem_filter, mem_univ, true_and]
  constructor
  · intro hy X hX
    exact (hbx X hX).trans ((hax X hX).symm.trans (hy X hX))
  · intro hy X hX
    exact (hax X hX).trans ((hbx X hX).symm.trans (hy X hX))

omit [Fintype V] [DecidableEq V] in
/-- Deleting an edge of a tree separates its endpoints. -/
theorem cc4_tree_edge_separates (T : SimpleGraph V) (hT : T.IsTree)
    {i j : V} (hij : T.Adj i j) : ¬ (T.deleteEdges {s(i,j)}).Reachable i j := by
  have hb : T.IsBridge s(i,j) :=
    (isAcyclic_iff_forall_adj_isBridge.mp hT.isAcyclic) hij
  exact (isBridge_iff.mp hb)

omit [Fintype V] [DecidableEq V] in
/-- Nodes in a branch cannot be its base node. -/
theorem cc4_branch_node_ne_base {P : Finset (Finset V)} (T : SimpleGraph ↥P)
    (hT : T.IsTree) (i j : ↥P) (hij : T.Adj i j)
    {k : ↥P} (hk : (T.deleteEdges {s(i,j)}).Reachable j k) : k ≠ i := by
  intro hki
  subst k
  have hji : (T.deleteEdges {s(i,j)}).Reachable j i := hk
  exact cc4_tree_edge_separates T hT hij (by simpa [reachable_comm] using hji)

/-- A branch from a node contains no vertices of that node. -/
theorem cc4_node_outside_branch {L : Finset (Finset V)}
    (T : SimpleGraph ↥(cc4Blocks L))
    (hT : T.IsTree) (i j : ↥(cc4Blocks L)) (hij : T.Adj i j) :
    Disjoint i.val (cc4Branch T i j) := by
  rw [Finset.disjoint_left]
  intro u hui hub
  rw [cc4Branch, mem_biUnion] at hub
  obtain ⟨k, hk, huk⟩ := hub
  have hki : k ≠ i := cc4_branch_node_ne_base T hT i j hij (mem_filter.mp hk).2
  have hdis : Disjoint i.val k.val := cc4_blocks_disjoint i k hki.symm
  have hnot := (Finset.disjoint_left.mp hdis) (show u ∈ i.val from hui)
  exact hnot huk

variable {L : Finset (Finset V)} (T : SimpleGraph ↥(cc4Blocks L))

/-- A path in the branch towards j cannot use any edge incident with i.
In particular deleting ik instead still leaves a path to the same node. -/
private theorem avoid_other_edge (hT : T.IsTree) (i j k : ↥(cc4Blocks L))
    (hij : T.Adj i j) (a : ↥(cc4Blocks L))
    (ha : (T.deleteEdges {s(i,j)}).Reachable j a) :
    (T.deleteEdges {s(i,k)}).Reachable j a := by
  rw [reachable_iff_reflTransGen] at ha
  induction ha with
  | refl => exact Reachable.rfl
  | @tail a b hax hab ih =>
    have h := (reachable_iff_reflTransGen _ _).mpr hax
    have na := cc4_branch_node_ne_base T hT i j hij h
    have nb := cc4_branch_node_ne_base T hT i j hij (h.trans hab.reachable)
    apply ih.trans
    exact Adj.reachable (deleteEdges_adj.mpr ⟨(deleteEdges_adj.mp hab).1,
      by simp [na, nb]⟩)

/-- The branches towards distinct neighbours contain disjoint vertex sets. -/
theorem cc4_branches_disjoint (hT : T.IsTree) (i j k : ↥(cc4Blocks L))
    (hij : T.Adj i j) (hik : T.Adj i k) (hne : j ≠ k) :
    Disjoint (cc4Branch T i j) (cc4Branch T i k) := by
  apply Finset.disjoint_left.mpr
  intro x hx hy
  obtain ⟨a, ha, hxa⟩ := mem_biUnion.mp hx
  obtain ⟨b, hb, hxb⟩ := mem_biUnion.mp hy
  have heq : a = b := by_contra fun h => Finset.disjoint_left.mp (cc4_blocks_disjoint a b h) hxa hxb
  subst b
  have hj := avoid_other_edge T hT i j k hij a (mem_filter.mp ha).2
  have hk : (T.deleteEdges {s(i,k)}).Reachable k a := (mem_filter.mp hb).2
  have h : (T.deleteEdges {s(i,k)}).Adj i j :=
    deleteEdges_adj.mpr ⟨hij, by simp [hne, hik.ne]⟩
  exact cc4_tree_edge_separates T hT hik (h.reachable.trans (hj.trans hk.symm))

/-- Every vertex outside a block belongs to a branch. Follow a walk from
the block, keeping the neighbour used on the last departure from it. -/
theorem cc4_branch_cover (hT : T.IsTree) (i : ↥(cc4Blocks L)) (x : V)
    (hx : x ∉ i.val) : ∃ j, T.Adj i j ∧ x ∈ cc4Branch T i j := by
  have reach (a : ↥(cc4Blocks L)) : a = i ∨
      ∃ j, T.Adj i j ∧ (T.deleteEdges {s(i,j)}).Reachable j a := by
    have hw := (reachable_iff_reflTransGen _ _).mp (hT.connected.preconnected i a)
    induction hw with
    | refl => exact Or.inl rfl
    | @tail a b _ hab ih =>
      by_cases h : b = i
      · exact Or.inl h
      right
      rcases ih with rfl | ⟨j, hj, ha⟩
      · exact ⟨b, hab, Reachable.rfl⟩
      have ha' := cc4_branch_node_ne_base T hT i j hj ha
      refine ⟨j, hj, ha.trans (Adj.reachable ?_)⟩
      exact deleteEdges_adj.mpr ⟨hab, by simp [ha', h]⟩
  let a : ↥(cc4Blocks L) :=
    ⟨_, mem_image_of_mem (fun u => univ.filter fun v => ∀ X ∈ L, (u ∈ X ↔ v ∈ X))
      (mem_univ x)⟩
  have hxa : x ∈ a.val := mem_filter.mpr ⟨mem_univ _, fun _ _ => Iff.rfl⟩
  obtain he | ⟨j, hj, ha⟩ := reach a
  · exact (hx (he ▸ hxa)).elim
  exact ⟨j, hj, mem_biUnion.mpr ⟨a, mem_filter.mpr ⟨mem_univ _, ha⟩, hxa⟩⟩

end SnarkBounds
