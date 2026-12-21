module

public import SnarkBounds.PrismSubstitution.Model

@[expose] public section

namespace SnarkBounds.PrismSubstitution

variable {I : Type*} {V : I → Type*} {B : (i : I) → SimpleGraph (V i)}
  {d : (i : I) → V i} {G : SimpleGraph (PrismSubstitutionVertex V d)}

/-- The surviving end of the joining edge of colour `c` at piece `i`. -/
noncomputable def innerEnd (D : PrismSubstitution B d G) (i : I) (c : Fin 3) :
    {v : V i // v ≠ d i} :=
  ⟨Sym2.Mem.other (D.port i c).property,
    Sym2.other_ne ((B i).not_isDiag_of_mem_edgeSet (D.portEdge i c).property)
      (D.port i c).property⟩

theorem portEdge_eq_pair (D : PrismSubstitution B d G) (i : I) (c : Fin 3) :
    (D.portEdge i c).val = s(d i, (D.innerEnd i c).val) :=
  (Sym2.other_spec (D.port i c).property).symm

theorem copy_port_eq_pair (D : PrismSubstitution B d G) (i : I) (c : Fin 3) :
    D.copy i (D.portEdge i c) = s(.inl (D.join c i), .inr ⟨i, D.innerEnd i c⟩) := by
  apply (Sym2.mem_and_mem_iff (by simp)).mp
  constructor
  · apply (D.outer_inc (D.join c i) ⟨i, D.portEdge i c⟩).mpr
    exact ⟨c, (congrArg (fun j => (⟨j, D.portEdge j c⟩ : Σ j, (B j).edgeSet))
      ((D.join c).symm_apply_apply i)).symm⟩
  · apply (D.piece_inc i (D.innerEnd i c) ⟨i, D.portEdge i c⟩).mpr
    exact ⟨_, rfl, Sym2.other_mem (D.port i c).property⟩

theorem copy_link_eq_pair (D : PrismSubstitution B d G) (i : I)
    (x y : {v : V i // v ≠ d i}) (e : (B i).edgeSet) (he : e.val = s(x.val, y.val)) :
    D.copy i e = s(.inr ⟨i, x⟩, .inr ⟨i, y⟩) := by
  have hxy : x ≠ y := by
    intro h
    have hd := (B i).not_isDiag_of_mem_edgeSet e.property
    rw [he, h] at hd
    exact hd (Sym2.mk_isDiag_iff.mpr rfl)
  apply (Sym2.mem_and_mem_iff (by simpa)).mp
  exact ⟨(D.piece_inc i x ⟨i, e⟩).mpr ⟨e, rfl, by simp [he]⟩,
    (D.piece_inc i y ⟨i, e⟩).mpr ⟨e, rfl, by simp [he]⟩⟩

theorem copy_sigma_injective (D : PrismSubstitution B d G) :
    Function.Injective (fun f : Σ i, (B i).edgeSet => (D.edgeCopy f).val) :=
  fun _ _ h => D.edgeCopy.injective (Subtype.ext h)

theorem portEdge_injective (D : PrismSubstitution B d G) (i : I) :
    Function.Injective (D.portEdge i) :=
  fun _ _ h => (D.port i).injective (Subtype.ext h)

end SnarkBounds.PrismSubstitution
