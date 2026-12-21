module

public import SnarkBounds.CC4RegionEstimates

@[expose] public section

namespace SnarkBounds
open Finset SimpleGraph Cubic.Matching
open scoped Classical

variable {V : Type*} [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj] (F : PerfectMatchingEdges G)

/-- The B edges from "Perturbation with large squared sum". -/
noncomputable def cc4OddLinks : Finset (Sym2 V) :=
  let c := (twoFactorGraph (G.edgeFinset \ F.val)).connectedComponentMk
  (cc4Internal G F).filter fun e =>
    ¬ (Sym2.map c e).IsDiag ∧ ∀ v ∈ e, v ∉ cc4EvenVertices G F

/-- All vertices on complementary cycles touched by the selected links. -/
noncomputable def cc4SelectedVertices (S : Finset (Sym2 V)) : Finset V :=
  let c := (twoFactorGraph (G.edgeFinset \ F.val)).connectedComponentMk
  univ.filter fun v => ∃ e ∈ S, ∃ u ∈ e, c v = c u

/-- No two selected links touch the same complementary cycle. -/
def CC4Selection (S : Finset (Sym2 V)) : Prop :=
  let c := (twoFactorGraph (G.edgeFinset \ F.val)).connectedComponentMk
  S ⊆ cc4OddLinks G F ∧
    ∀ e ∈ S, ∀ e' ∈ S, ∀ u ∈ e, ∀ v ∈ e', c u = c v → e = e'

private theorem touched_bound (A : Finset V) :
    (A.biUnion fun v => incident G v ∩ F.val).card ≤ A.card := by
  refine card_biUnion_le.trans ?_
  simp [cc4_incident_matching]

theorem cc4_internal_split :
    (cc4Internal G F).card ≤ cc4DiscardCount G F +
      (cc4EvenVertices G F).card + (cc4OddLinks G F).card := by
  obtain ⟨D, _, hd, hloops, _⟩ := cc4_discarded_edges G F
  let A := cc4EvenVertices G F
  let E := A.biUnion fun v => incident G v ∩ F.val
  have hs : cc4Internal G F ⊆ D ∪ E ∪ cc4OddLinks G F := by
    intro e he
    have hf := (mem_filter.mp he).1
    by_cases hl : (Sym2.map
      (twoFactorGraph (G.edgeFinset \ F.val)).connectedComponentMk e).IsDiag
    · exact mem_union_left _ (mem_union_left _ (hloops e hf hl))
    by_cases ha : ∃ v ∈ e, v ∈ A
    · obtain ⟨v, hv, hva⟩ := ha
      exact mem_union_left _ (mem_union_right _ (mem_biUnion.mpr
        ⟨v, hva, mem_inter.mpr ⟨mem_filter.mpr ⟨F.property.1 hf, hv⟩, hf⟩⟩))
    exact mem_union_right _ (mem_filter.mpr ⟨he, hl, fun v hv h => ha ⟨v, hv, h⟩⟩)
  rw [← hd]
  exact (card_le_card hs).trans ((card_union_le ..).trans
    (Nat.add_le_add_right ((card_union_le ..).trans
      (Nat.add_le_add_left (touched_bound G F A) _)) _))

/-- Maximize the size of the selected family. Every unselected link must
meet a selected cycle, and the endpoints charged to it are all distinct. -/
theorem cc4_choose_links :
    ∃ S, CC4Selection G F S ∧ (cc4OddLinks G F).card ≤ (cc4SelectedVertices G F S).card := by
  let c := (twoFactorGraph (G.edgeFinset \ F.val)).connectedComponentMk
  let choices := (cc4OddLinks G F).powerset.filter (CC4Selection G F)
  have he : ∅ ∈ choices := by simp [choices, CC4Selection]
  obtain ⟨S, hs, hmax⟩ := exists_max_image choices card ⟨_, he⟩
  have ok := (mem_filter.mp hs).2
  let A := cc4SelectedVertices G F S
  have covers (e) (he : e ∈ cc4OddLinks G F) : ∃ v ∈ e, v ∈ A := by
    by_contra hn
    have avoid (u) (hu : u ∈ e) (b) (hb : b ∈ S) (v) (hv : v ∈ b) (h : c u = c v) :
        False := hn ⟨u, hu, mem_filter.mpr ⟨mem_univ _, b, hb, v, hv, h⟩⟩
    have hnot : e ∉ S := fun h => avoid _ e.out_fst_mem e h _ e.out_fst_mem rfl
    have hsub := insert_subset he ok.1
    have hnew : insert e S ∈ choices := by
      refine mem_filter.mpr ⟨mem_powerset.mpr hsub, hsub, ?_⟩
      intro a ha b hb u hu v hv h
      rcases mem_insert.mp ha with rfl | haS <;> rcases mem_insert.mp hb with rfl | hbS
      · rfl
      · exact (avoid u hu b hbS v hv h).elim
      · exact (avoid v hv a haS u hu h.symm).elim
      · exact ok.2 a haS b hbS u hu v hv h
    have hle := hmax _ hnew
    rw [card_insert_of_notMem hnot] at hle
    omega
  refine ⟨S, ok, le_trans (card_le_card ?_) (touched_bound G F A)⟩
  intro e he
  have hf := (mem_filter.mp (mem_filter.mp he).1).1
  obtain ⟨v, hv, hva⟩ := covers e he
  exact mem_biUnion.mpr ⟨v, hva, mem_inter.mpr ⟨mem_filter.mpr ⟨F.property.1 hf, hv⟩, hf⟩⟩

end SnarkBounds
