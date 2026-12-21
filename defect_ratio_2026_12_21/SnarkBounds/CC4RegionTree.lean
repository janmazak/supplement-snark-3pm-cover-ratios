module

public import SnarkBounds.CC4Uncrossing
public import SnarkBounds.CC4ComponentCuts
public import Mathlib.Combinatorics.SimpleGraph.Acyclic

@[expose] public section

namespace SnarkBounds

open Finset SimpleGraph Cubic.Matching
open scoped Classical

variable {V : Type*} [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj] (F : PerfectMatchingEdges G)

/-- All shores, including both orientations of each matching five-cut. -/
noncomputable def cc4FiveShores : Finset (Finset V) :=
  univ.filter fun X => (edgeBoundary G X).card = 5 ∧ edgeBoundary G X ⊆ F.val

/-- At an intermediate stage the shore family L distinguishes some of the
regions. Vertices on the same complementary cycle cannot be separated by L. -/
noncomputable def cc4Blocks (L : Finset (Finset V)) : Finset (Finset V) :=
  univ.image fun u => univ.filter fun v => ∀ X ∈ L, (u ∈ X ↔ v ∈ X)

noncomputable abbrev cc4Regions := cc4Blocks (cc4FiveShores G F)

/-- Branch at i in the direction of j. Node labels are sets of graph vertices. -/
noncomputable def cc4Branch {P : Finset (Finset V)} (T : SimpleGraph ↥P) (i j : ↥P) :
    Finset V :=
  (univ.filter fun k => (T.deleteEdges {s(i,j)}).Reachable j k).biUnion Subtype.val

/-- Only cuts displayed by tree edges have to be matching five-cuts.
The tree need not display every matching five-cut. -/
def CC4Displays {P : Finset (Finset V)} (T : SimpleGraph ↥P) : Prop :=
  T.IsTree ∧ ∀ i j, T.Adj i j → cc4Branch T i j ∈ cc4FiveShores G F

def CC4RespectsBranches {P : Finset (Finset V)} (T : SimpleGraph ↥P)
    (i : ↥P) (X : Finset V) : Prop :=
  ∀ j, T.Adj i j → cc4Branch T i j ⊆ X ∨ Disjoint (cc4Branch T i j) X

/-- The node split in Lemma 9: split one node along the chosen shore
and reattach its branches without changing the old cuts. -/
def CC4SplitNode : Prop :=
  ∀ (L : Finset (Finset V)), L ⊆ cc4FiveShores G F →
    ∀ T : SimpleGraph ↥(cc4Blocks L), CC4Displays G F T →
    ∀ i, ∀ u ∈ i.val, ∀ v ∈ i.val, ∀ Y ∈ cc4FiveShores G F, u ∈ Y → v ∉ Y →
    CC4RespectsBranches T i Y →
    ∃ T' : SimpleGraph ↥(cc4Blocks (insert Y L)), CC4Displays G F T'

/-- The two operations used in the maximality argument. -/
structure CC4TreeSteps : Prop where
  uncrossBranches : ∀ (L : Finset (Finset V)), L ⊆ cc4FiveShores G F →
    ∀ T : SimpleGraph ↥(cc4Blocks L), CC4Displays G F T →
    ∀ i, ∀ u ∈ i.val, ∀ v ∈ i.val, ∀ X ∈ cc4FiveShores G F, u ∈ X → v ∉ X →
    ∃ Y ∈ cc4FiveShores G F, u ∈ Y ∧ v ∉ Y ∧ CC4RespectsBranches T i Y
  splitNode : CC4SplitNode G F

/-- The termination and identification of the nodes in "Tree of regions".
Use a largest feasible family of shores. A split would add a new shore. -/
theorem cc4_tree_of_steps [Nonempty V] (steps : CC4TreeSteps G F) :
    ∃ T : SimpleGraph ↥(cc4Regions G F), CC4Displays G F T := by
  let feasible := (cc4FiveShores G F).powerset.filter fun L =>
    ∃ T : SimpleGraph ↥(cc4Blocks L), CC4Displays G F T
  have start : ∅ ∈ feasible := by
    refine mem_filter.mpr ⟨mem_powerset.mpr (empty_subset _), ?_⟩
    have h : cc4Blocks (∅ : Finset (Finset V)) = {univ} := by
      simp [cc4Blocks, image_const]
    rw [h]
    exact ⟨⊥, .of_subsingleton, fun _ _ h => False.elim h⟩
  obtain ⟨L, hL, hmax⟩ := exists_max_image feasible card ⟨_, start⟩
  obtain ⟨hs, T, ht⟩ := mem_filter.mp hL
  have hsub := mem_powerset.mp hs
  have same (u v : V) (huv : ∀ Y ∈ L, (u ∈ Y ↔ v ∈ Y))
      (X) (hx : X ∈ cc4FiveShores G F) (hu : u ∈ X) : v ∈ X := by
    by_contra hv
    let i : ↥(cc4Blocks L) :=
      ⟨_, mem_image_of_mem (fun w => univ.filter fun z => ∀ Y ∈ L, (w ∈ Y ↔ z ∈ Y))
        (mem_univ u)⟩
    have hu' : u ∈ i.val := mem_filter.mpr ⟨mem_univ _, fun _ _ => Iff.rfl⟩
    have hv' : v ∈ i.val := mem_filter.mpr ⟨mem_univ _, huv⟩
    obtain ⟨Y, hy, huy, hvy, hb⟩ :=
      steps.uncrossBranches L hsub T ht i u hu' v hv' X hx hu hv
    have hnew : insert Y L ∈ feasible := mem_filter.mpr
      ⟨mem_powerset.mpr (insert_subset hy hsub),
        steps.splitNode L hsub T ht i u hu' v hv' Y hy huy hvy hb⟩
    have hn : Y ∉ L := fun hyL => hvy ((huv Y hyL).mp huy)
    have hle := hmax _ hnew
    rw [card_insert_of_notMem hn] at hle
    omega
  have heq : cc4Regions G F = cc4Blocks L := by
    apply image_congr
    intro u _
    apply filter_congr
    intro v _
    exact ⟨fun h X hx => h X (hsub hx), fun h X hx =>
      ⟨same u v h X hx, same v u (fun Y hy => (h Y hy).symm) X hx⟩⟩
  rw [heq]
  exact ⟨T, ht⟩

end SnarkBounds
