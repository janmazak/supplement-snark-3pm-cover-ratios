module

public import SnarkBounds.Conjectures

@[expose] public section

namespace SnarkBounds
open Finset SimpleGraph Cubic.Matching

variable {V : Type*} [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]
variable (F : PerfectMatchingEdges G) (X : Finset V)

/-- Every complementary component lies entirely on one side of a cut in F. -/
theorem cc4_cut_side_constant_on_two_factor_components
    (hcut : edgeBoundary G X ⊆ F.val) (u v : V)
    (hcomp : (twoFactorGraph (G.edgeFinset \ F.val)).connectedComponentMk u =
      (twoFactorGraph (G.edgeFinset \ F.val)).connectedComponentMk v) :
    u ∈ X ↔ v ∈ X := by
  let H := twoFactorGraph (G.edgeFinset \ F.val)
  have hreach : H.Reachable u v := ConnectedComponent.eq.mp hcomp
  clear hcomp
  obtain ⟨p⟩ := hreach
  induction p with
  | nil => rfl
  | @cons a b c hadj p ih =>
    have hmem : s(a,b) ∈ G.edgeFinset \ F.val := by
      simp only [H, twoFactorGraph, fromEdgeSet_adj] at hadj
      exact hadj.1
    obtain ⟨he, hn⟩ := mem_sdiff.mp hmem
    apply Iff.trans _ ih
    constructor
    · intro ha
      by_contra hb
      exact hn (hcut (mem_filter.mpr ⟨he, a, ha, b, hb, rfl⟩))
    · intro hb
      by_contra ha
      exact hn (hcut (mem_filter.mpr ⟨he, b, hb, a, ha, Sym2.eq_swap⟩))

/-- A crossing edge does not contract to a loop. -/
theorem cc4_crossing_edge_nondiagonal (hcut : edgeBoundary G X ⊆ F.val)
    (e : Sym2 V) (he : e ∈ edgeBoundary G X) :
    ¬ (Sym2.map (twoFactorGraph (G.edgeFinset \ F.val)).connectedComponentMk e).IsDiag := by
  obtain ⟨_, a, ha, b, hb, rfl⟩ := mem_filter.mp he
  intro hd
  exact hb ((cc4_cut_side_constant_on_two_factor_components G F X hcut a b
    (Sym2.mk_isDiag_iff.mp hd)).mp ha)

/-- A cut contained in F includes entire parallel classes of the contraction. -/
theorem cc4_same_component_pair_edges_cross (hcut : edgeBoundary G X ⊆ F.val)
    (e : Sym2 V) (he : e ∈ edgeBoundary G X)
    (e' : Sym2 V) (he' : e' ∈ F.val)
    (hc : Sym2.map (twoFactorGraph (G.edgeFinset \ F.val)).connectedComponentMk e' =
      Sym2.map (twoFactorGraph (G.edgeFinset \ F.val)).connectedComponentMk e) :
    e' ∈ edgeBoundary G X := by
  obtain ⟨_, a, ha, b, hb, rfl⟩ := mem_filter.mp he
  obtain ⟨u, v, rfl⟩ := sym2_exists e'
  have same := cc4_cut_side_constant_on_two_factor_components G F X hcut
  refine mem_filter.mpr ⟨F.property.1 he', ?_⟩
  rcases Sym2.eq_iff.mp hc with ⟨hu, hv⟩ | ⟨hu, hv⟩
  · exact ⟨u, (same u a hu).mpr ha, v, mt (same v b hv).mp hb, rfl⟩
  · exact ⟨v, (same v a hv).mpr ha, u, mt (same u b hu).mp hb, Sym2.eq_swap⟩

end SnarkBounds
