module

public import Cubic.SmallCuts
public import SnarkBounds.PrismSubstitution.CutTransfer
public import SnarkBounds.PrismSubstitution.Restrict

@[expose] public section

open Finset SimpleGraph

namespace SnarkBounds.PrismSubstitution

/-- Number the three edges at a vertex of a cubic graph in any order. -/
noncomputable def portOfCubic {W : Type*} [Fintype W] [DecidableEq W]
    (H : SimpleGraph W) [DecidableRel H.Adj] (hc : H.IsCubic) (v : W) :
    Fin 3 ≃ {e : H.edgeSet // v ∈ e.val} := by
  classical
  let equiv : {e : H.edgeSet // v ∈ e.val} ≃ incident H v :=
    { toFun := fun e => ⟨e.val.val, mem_filter.mpr ⟨mem_edgeFinset.mpr e.val.property, e.property⟩⟩
      invFun := fun e => ⟨⟨e.val, mem_edgeFinset.mp (mem_filter.mp e.property).1⟩,
        (mem_filter.mp e.property).2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  apply Fintype.equivOfCardEq
  rw [Fintype.card_fin, Fintype.card_congr equiv, Fintype.card_coe]
  exact ((isCubic_iff_incident_card_eq_three H).mp hc v).symm

/-- A piece boundary is a cycle-separating 3-cut in a substitution with a
3-edge-connected host. Each side has at least two vertices, so cubicity
and a boundary of size 3 force a cycle on each side. -/
theorem cyclicallyExactly_three {I : Type*} {V : I → Type*}
    [Fintype I] [DecidableEq I] [Nonempty I] [∀ i, Fintype (V i)] [∀ i, DecidableEq (V i)]
    {B : (i : I) → SimpleGraph (V i)} [∀ i, DecidableRel (B i).Adj]
    {d : (i : I) → V i} {G : SimpleGraph (PrismSubstitutionVertex V d)} [DecidableRel G.Adj]
    (D : PrismSubstitution B d G) (hHost : HostThreeEdgeConnected D.join)
    (hBC : ∀ i, (B i).IsCubic) (hB : ∀ i, (B i).EdgeBoundaryAtLeast 3)
    (hC : G.IsCubic) (hI : 2 ≤ Fintype.card I) : G.CyclicallyExactly 3 := by
  classical
  have hK := D.edgeBoundaryAtLeast_three hHost hB
  refine ⟨fun X hX => hK X hX.1 hX.2.1, ?_⟩
  let i : I := Classical.choice inferInstance
  let X := D.pieceShore i
  have hsize : (G.edgeBoundary X).card = 3 := D.pieceShore_boundary_card i
  have hsizec : (G.edgeBoundary (univ \ X)).card = 3 := by
    simpa only [G.edgeBoundary_compl] using hsize
  have hX : 2 ≤ X.card := by
    change 2 ≤ (D.pieceShore i).card
    have h := (B i).degree_lt_card_verts (d i)
    rw [hBC i (d i), ← D.pieceShore_card i] at h
    exact by omega
  have hXc : 2 ≤ (univ \ X).card := by
    let f (y : I) : (univ \ X : Finset _) := ⟨.inl y, by simp [X]⟩
    have h := Fintype.card_le_of_injective f (by intro y z h; simpa [f] using congrArg Subtype.val h)
    rw [Fintype.card_coe] at h
    exact hI.trans h
  have cyclic (S : Finset (PrismSubstitutionVertex V d)) (hl : 2 ≤ S.card)
      (hs : (G.edgeBoundary S).card = 3) : S.Nonempty ∧ G.cyclicShore S := by
    have hn : S.Nonempty := card_pos.mp (by omega)
    refine ⟨hn, ?_⟩
    intro acyclic
    have hge := SimpleGraph.card_edgeBoundary_ge_of_isAcyclic_of_cubic G hC S hn acyclic
    omega
  obtain ⟨hn, hy⟩ := cyclic X hX hsize
  obtain ⟨hnc, hyc⟩ := cyclic (univ \ X) hXc hsizec
  exact ⟨X, ⟨hn, hnc, hy, hyc⟩, hsize⟩

end SnarkBounds.PrismSubstitution
