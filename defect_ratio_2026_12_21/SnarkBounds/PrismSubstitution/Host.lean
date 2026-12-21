module

public import SnarkBounds.PrismSubstitution.Model

@[expose] public section

namespace SnarkBounds.PrismSubstitution

/-- A host edge is indexed by its replaced endpoint and its colour. -/
def hostCut {I : Type*} [Fintype I] (join : Fin 3 → I ≃ I)
    (side : I ⊕ I → Bool) : Finset (I × Fin 3) :=
  Finset.univ.filter (fun p => side (.inl p.1) ≠ side (.inr (join p.2 p.1)))

/-- Every cut with both sides nonempty in the coloured host has at least
three edges. The left class consists of the vertices to be replaced. -/
def HostThreeEdgeConnected {I : Type*} [Fintype I] (join : Fin 3 → I ≃ I) : Prop :=
  ∀ side : I ⊕ I → Bool, (∃ x y, side x ≠ side y) → 3 ≤ (hostCut join side).card

/-- Represent the same coloured host after an identical relabelling of both classes. -/
def relabelJoin {I J : Type*} (e : I ≃ J) (join : Fin 3 → J ≃ J) (c : Fin 3) : I ≃ I :=
  e.trans ((join c).trans e.symm)

theorem HostThreeEdgeConnected.relabel {I J : Type*} [Fintype I] [Fintype J]
    {join : Fin 3 → J ≃ J} (h : HostThreeEdgeConnected join) (e : I ≃ J) :
    HostThreeEdgeConnected (relabelJoin e join) := by
  intro side hn
  let host := Equiv.sumCongr e e
  let tag : J ⊕ J → Bool := side ∘ host.symm
  have ht : ∃ x y, tag x ≠ tag y := by
    obtain ⟨x, y, hxy⟩ := hn
    exact ⟨host x, host y, by simpa [tag] using hxy⟩
  apply (h tag ht).trans
  apply Finset.card_le_card_of_injOn (fun p : J × Fin 3 => (e.symm p.1, p.2))
  · rintro ⟨i, c⟩ hp
    change (i, c) ∈ hostCut join tag at hp
    change (e.symm i, c) ∈ hostCut (relabelJoin e join) side
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_univ _, ?_⟩
    have hcross := (Finset.mem_filter.mp hp).2
    change side (.inl (e.symm i)) ≠ side (.inr (e.symm (join c i))) at hcross
    simpa [relabelJoin] using hcross
  · intro x _ y _ hp
    exact Prod.ext (e.symm.injective (congrArg Prod.fst hp))
      (congrArg (fun p : I × Fin 3 => p.2) hp)

end SnarkBounds.PrismSubstitution
