module

public import SnarkBounds.CC4BranchPartition

@[expose] public section

namespace SnarkBounds
open Finset SimpleGraph Cubic.Matching
open scoped Classical

variable {V : Type*} [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj] (F : PerfectMatchingEdges G)

/-- Uncross with one branch, preserving membership outside it. In the
even case uncross the opposite shore and take the complement back. -/
theorem cc4_uncross_one_branch (hC : IsCubic G) (hc : CyclicallyAtLeast G 4)
    (X B : Finset V) (hx : X ∈ cc4FiveShores G F) (hb : B ∈ cc4FiveShores G F) :
    ∃ Y ∈ cc4FiveShores G F, (B ⊆ Y ∨ Disjoint B Y) ∧
      ∀ z ∉ B, (z ∈ Y ↔ z ∈ X) := by
  obtain ⟨hbcard, hbsub⟩ := (mem_filter.mp hb).2
  have add (A : Finset V) (ha : A ∈ cc4FiveShores G F) (ho : Odd (A ∩ B).card) :
      A ∪ B ∈ cc4FiveShores G F := by
    obtain ⟨hacard, hasub⟩ := (mem_filter.mp ha).2
    obtain ⟨_, hcard, _, hsub⟩ :=
      cc4_uncross_five_cuts G hC hc F A B hacard hbcard hasub hbsub ho
    exact mem_filter.mpr ⟨mem_univ _, hcard, hsub⟩
  have flip (A : Finset V) (ha : A ∈ cc4FiveShores G F) :
      univ \ A ∈ cc4FiveShores G F := by
    refine mem_filter.mpr ⟨mem_univ _, ?_⟩
    rw [G.edgeBoundary_compl]
    exact (mem_filter.mp ha).2
  by_cases ho : Odd (X ∩ B).card
  · exact ⟨X ∪ B, add X hx ho, Or.inl subset_union_right, fun z hz => by simp [hz]⟩
  have hinter : Odd ((univ \ X) ∩ B).card := by
    have hsum := card_inter_add_card_sdiff B X
    have heq : B \ X = (univ \ X) ∩ B := by ext z; simp [and_comm]
    rw [heq, inter_comm B X] at hsum
    have hpar := cubic_boundary_parity G hC B
    rw [Nat.odd_iff] at ho ⊢
    omega
  refine ⟨_, flip _ (add _ (flip _ hx) hinter), Or.inr ?_, fun z hz => by simp [hz]⟩
  exact Finset.disjoint_left.mpr fun _ hz hy => (mem_sdiff.mp hy).2 (mem_union_right _ hz)

/-- Process the neighbours in any order. Since distinct branches are disjoint,
each uncrossing leaves the already processed branches intact. -/
theorem cc4_uncross_branches (hC : IsCubic G) (hc : CyclicallyAtLeast G 4)
    {L : Finset (Finset V)} (T : SimpleGraph ↥(cc4Blocks L)) (ht : CC4Displays G F T)
    (i : ↥(cc4Blocks L)) (u : V) (hu : u ∈ i.val) (v : V) (hv : v ∈ i.val)
    (X : Finset V) (hx : X ∈ cc4FiveShores G F) (hux : u ∈ X) (hvx : v ∉ X) :
    ∃ Y ∈ cc4FiveShores G F, u ∈ Y ∧ v ∉ Y ∧ CC4RespectsBranches T i Y := by
  have process (S : Finset ↥(cc4Blocks L)) (hs : S ⊆ T.neighborFinset i) :
      ∃ Y ∈ cc4FiveShores G F, u ∈ Y ∧ v ∉ Y ∧
        ∀ j ∈ S, cc4Branch T i j ⊆ Y ∨ Disjoint (cc4Branch T i j) Y := by
    induction S using Finset.induction_on with
    | empty => exact ⟨X, hx, hux, hvx, by simp⟩
    | @insert j S hj ih =>
      obtain ⟨hij, hS⟩ := insert_subset_iff.mp hs
      have ha := (T.mem_neighborFinset i j).mp hij
      obtain ⟨Z, hz, huz, hvz, old⟩ := ih hS
      obtain ⟨Y, hy, new, keep⟩ :=
        cc4_uncross_one_branch G F hC hc Z _ hz (ht.2 i j ha)
      have out := Finset.disjoint_left.mp (cc4_node_outside_branch T ht.1 i j ha)
      refine ⟨Y, hy, (keep u (out hu)).mpr huz, mt (keep v (out hv)).mp hvz, ?_⟩
      intro k hk
      rcases mem_insert.mp hk with rfl | hk
      · exact new
      have hd := cc4_branches_disjoint T ht.1 i k j ((T.mem_neighborFinset i k).mp (hS hk))
        ha (fun h => hj (h ▸ hk))
      have same (z) (hz : z ∈ cc4Branch T i k) := keep z (Finset.disjoint_left.mp hd hz)
      rcases old k hk with sub | dis
      · exact Or.inl fun z hz => (same z hz).mpr (sub hz)
      · exact Or.inr (Finset.disjoint_left.mpr fun z hz hy =>
          Finset.disjoint_left.mp dis hz ((same z hz).mp hy))
  obtain ⟨Y, hy, huy, hvy, all⟩ := process _ (Subset.refl _)
  exact ⟨Y, hy, huy, hvy, fun j hj => all j ((T.mem_neighborFinset i j).mpr hj)⟩

/-- Lemma 9 with only the split of one node left as a hypothesis. -/
theorem cc4_tree_of_split [Nonempty V] (hC : IsCubic G) (hc : CyclicallyAtLeast G 4)
    (split : CC4SplitNode G F) :
    ∃ T : SimpleGraph ↥(cc4Regions G F), CC4Displays G F T :=
  cc4_tree_of_steps G F ⟨fun _ _ T => cc4_uncross_branches G F hC hc T, split⟩

end SnarkBounds
