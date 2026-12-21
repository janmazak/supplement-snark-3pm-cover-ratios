module

public import SnarkBounds.CC4Squares
public import SnarkBounds.CC4Discarded
public import SnarkBounds.CC4Saturation

@[expose] public section

namespace SnarkBounds

open Finset SimpleGraph Cubic.Matching
open scoped Classical

variable {V : Type*} [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]

/-- Choose the sign of a solution of the homogeneous system. -/
theorem cc4_of_saturated_coordinates (G : SimpleGraph V) [DecidableRel G.Adj]
    (hC : IsCubic G) (F : Cubic.Matching.PerfectMatchingEdges G) (h : Sym2 V → ℝ)
    (hz : ∀ v, ∑ e ∈ incident G v, h e = 0)
    (hb : ∀ e ∈ G.edgeFinset, |h e| ≤ 1)
    (hc : ∀ X, edgeBoundary G X ⊆ F.val → ∑ e ∈ edgeBoundary G X, h e = 0)
    (T : Finset (Sym2 V)) (ht : T ⊆ G.edgeFinset) (hs : ∀ e ∈ T, |h e| = 1) :
    ∃ g : Sym2 V → ℝ, cc4Admissible G F.val g ∧
      (T.card : ℝ) ≤ 2 * ∑ e ∈ G.edgeFinset \ F.val, g e ^ 2 := by
  have hw := cc4_saturated_bound G hC F h hz T ht hs
  by_cases hf : ∑ e ∈ F.val, h e ≤ 0
  · exact ⟨h, ⟨hz, hb, hf, fun X hx => (hc X hx).le, fun X _ => hc X⟩, hw⟩
  refine ⟨fun e => -h e, ⟨?_, ?_, ?_, ?_, ?_⟩, ?_⟩
  · intro v
    rw [sum_neg_distrib, hz, neg_zero]
  · simpa only [abs_neg] using hb
  · rw [sum_neg_distrib]
    linarith
  · intro X hx
    rw [sum_neg_distrib, hc X hx, neg_zero]
  · intro X _ hx
    rw [sum_neg_distrib, hc X hx, neg_zero]
  · simpa only [neg_sq] using hw

/-- Loops and parallel edges (the quotient bound in Theorem 2).
For the complementary cycles we use the connected components of G minus F.
The equations are indexed by the vertices and the distinct nonloop images. -/
theorem cc4_quotient_bound (hC : IsCubic G) (F : PerfectMatchingEdges G) :
    ∃ h : Sym2 V → ℝ, cc4Admissible G F.val h ∧
      (cc4DiscardCount G F : ℝ) ≤ 2 * ∑ e ∈ G.edgeFinset \ F.val, h e ^ 2 := by
  let c := (twoFactorGraph (G.edgeFinset \ F.val)).connectedComponentMk
  let q := Sym2.map c
  let K := (F.val.image q).filter (fun k => ¬ k.IsDiag)
  let A : V ⊕ ↥K → Finset (Sym2 V) :=
    Sum.elim (incident G) (fun k => F.val.filter (fun e => q e = k.val))
  obtain ⟨h, T, ht, hA, hb, hs, hdim⟩ := cc4_saturate_edge_sums G.edgeFinset A
  have hcount : cc4DiscardCount G F ≤ T.card := by
    rw [Fintype.card_sum, Fintype.card_coe] at hdim
    change F.val.card - K.card ≤ T.card
    have := cubic_edge_count G hC
    have := matching_card_eq G F
    omega
  have hz (v : V) : ∑ e ∈ incident G v, h e = 0 := hA (.inl v)
  have hc (X : Finset V) (hx : edgeBoundary G X ⊆ F.val) :
      ∑ e ∈ edgeBoundary G X, h e = 0 := by
    let B := edgeBoundary G X
    have him (e) (he : e ∈ B) : q e ∈ B.image q := mem_image_of_mem q he
    rw [← sum_fiberwise_of_maps_to him]
    apply sum_eq_zero
    intro k hk
    obtain ⟨e, he, rfl⟩ := mem_image.mp hk
    have hke : q e ∈ K := mem_filter.mpr ⟨mem_image_of_mem q (hx he),
      cc4_crossing_edge_nondiagonal G F X hx e he⟩
    have heq : B.filter (fun a => q a = q e) = F.val.filter (fun a => q a = q e) := by
      ext a
      simp only [mem_filter]
      exact ⟨fun ha => ⟨hx ha.1, ha.2⟩, fun ha =>
        ⟨cc4_same_component_pair_edges_cross G F X hx e he a ha.1 ha.2, ha.2⟩⟩
    rw [heq]
    exact hA (.inr ⟨q e, hke⟩)
  obtain ⟨g, hg, hsq⟩ := cc4_of_saturated_coordinates G hC F h hz hb hc T ht hs
  exact ⟨g, hg, (Nat.cast_le.mpr hcount).trans hsq⟩

end SnarkBounds
