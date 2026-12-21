module

public import SnarkBounds.CC4VertexSums
public import SnarkBounds.CC4CutChecks
public import Cubic.CyclicParts.Submodular

@[expose] public section

namespace SnarkBounds
open Finset SimpleGraph Cubic.Matching

variable {V : Type*} [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]

lemma cc4_odd_matching_cut_ge_five (hC : IsCubic G) (hc : CyclicallyAtLeast G 4)
    (F : PerfectMatchingEdges G) (X : Finset V) (ho : Odd X.card)
    (hF : edgeBoundary G X ⊆ F.val) : 5 ≤ (edgeBoundary G X).card := by
  rcases cc4_odd_cut_cases G hC hc X ho with ⟨v, hv⟩ | hk
  · rw [hv] at hF
    have hd := cc4_incident_missing G hC F v
    simp [sdiff_eq_empty_iff_subset.mpr hF] at hd
  · exact hk

/-- Uncross a branch B with X, oriented so their intersection has odd order.
Both new boundaries are five-cuts contained in the original perfect matching. -/
theorem cc4_uncross_five_cuts (hC : IsCubic G) (hc : CyclicallyAtLeast G 4)
    (F : PerfectMatchingEdges G) (X B : Finset V)
    (hx : (edgeBoundary G X).card = 5) (hb : (edgeBoundary G B).card = 5)
    (hxf : edgeBoundary G X ⊆ F.val) (hbf : edgeBoundary G B ⊆ F.val)
    (ho : Odd (X ∩ B).card) :
    (edgeBoundary G (X ∩ B)).card = 5 ∧ (edgeBoundary G (X ∪ B)).card = 5 ∧
    edgeBoundary G (X ∩ B) ⊆ F.val ∧ edgeBoundary G (X ∪ B) ⊆ F.val := by
  have hi : edgeBoundary G (X ∩ B) ⊆ F.val := by
    intro e he
    obtain ⟨heG, u, hu, v, hv, heq⟩ := mem_filter.mp he
    obtain ⟨hux, hub⟩ := mem_inter.mp hu
    by_cases h : v ∈ X
    · exact hbf (mem_filter.mpr ⟨heG, u, hub, v, fun a => hv (mem_inter.mpr ⟨h,a⟩), heq⟩)
    · exact hxf (mem_filter.mpr ⟨heG, u, hux, v, h, heq⟩)
  have hu : edgeBoundary G (X ∪ B) ⊆ F.val := by
    intro e he
    obtain ⟨heG, u, hu, v, hv, heq⟩ := mem_filter.mp he
    rcases mem_union.mp hu with h | h
    · exact hxf (mem_filter.mpr ⟨heG, u, h, v, fun a => hv (mem_union_left _ a), heq⟩)
    · exact hbf (mem_filter.mpr ⟨heG, u, h, v, fun a => hv (mem_union_right _ a), heq⟩)
  have huo : Odd (X ∪ B).card := by
    have := card_union_add_card_inter X B
    have h1 := cubic_boundary_parity G hC X
    have h2 := cubic_boundary_parity G hC B
    rw [Nat.odd_iff] at ho ⊢
    omega
  have h1 := cc4_odd_matching_cut_ge_five G hC hc F _ ho hi
  have h2 := cc4_odd_matching_cut_ge_five G hC hc F _ huo hu
  have h3 := card_edgeBoundary_inter_add_card_edgeBoundary_union_le G X B
  exact ⟨by omega, by omega, hi, hu⟩

end SnarkBounds
