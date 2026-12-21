module

public import SnarkBounds.PrismSubstitution.Endpoints
public import SnarkBounds.PrismSubstitution.Construction

@[expose] public section

open Finset SimpleGraph

namespace SnarkBounds.PrismSubstitution

variable {I : Type*} [Fintype I] [DecidableEq I]
variable {V : I → Type*} [∀ i, Fintype (V i)] [∀ i, DecidableEq (V i)]
variable {B : (i : I) → SimpleGraph (V i)} [∀ i, DecidableRel (B i).Adj]
variable {d : (i : I) → V i}
variable {G : SimpleGraph (PrismSubstitutionVertex V d)} [DecidableRel G.Adj]

/-- Vertex substitution preserves cubicity: surviving vertices keep their degree,
and each outer vertex has one incident edge of each joining colour. -/
theorem isCubic (D : PrismSubstitution B d G)
    (hBC : ∀ i, (B i).IsCubic) : G.IsCubic := by
  classical
  apply (SimpleGraph.isCubic_iff_incident_card_eq_three G).2
  intro w
  cases w with
  | inr p =>
      let i := p.1
      let v := p.2
      let source : Finset (Sym2 (V i)) := SimpleGraph.incident (B i) v.1
      let target : Finset (Sym2 (PrismSubstitutionVertex V d)) :=
        SimpleGraph.incident G (Sum.inr ⟨i, v⟩)
      let image (e : Sym2 (V i)) (_he : e ∈ source) : Sym2 (PrismSubstitutionVertex V d) := by
        classical
        let ee : (B i).edgeSet := ⟨e, SimpleGraph.mem_edgeFinset.mp
          ((SimpleGraph.mem_incident (B i) v.1 e).mp _he).1⟩
        exact D.copy i ee
      have himage (e : Sym2 (V i)) (he : e ∈ source) : image e he ∈ target := by
        let ee : (B i).edgeSet := ⟨e, SimpleGraph.mem_edgeFinset.mp
          ((SimpleGraph.mem_incident (B i) v.1 e).mp he).1⟩
        apply (SimpleGraph.mem_incident G (Sum.inr ⟨i, v⟩) (image e he)).mpr
        constructor
        · exact SimpleGraph.mem_edgeFinset.mpr (D.edgeCopy ⟨i, ee⟩).property
        · change (Sum.inr ⟨i, v⟩ : PrismSubstitutionVertex V d) ∈ (D.edgeCopy ⟨i, ee⟩).val
          exact (D.piece_inc i v ⟨i, ee⟩).mpr ⟨ee, rfl,
            ((SimpleGraph.mem_incident (B i) v.1 e).mp he).2⟩
      have hinj (e₁ : Sym2 (V i)) (he₁ : e₁ ∈ source)
          (e₂ : Sym2 (V i)) (he₂ : e₂ ∈ source) (h : image e₁ he₁ = image e₂ he₂) : e₁ = e₂ := by
        let ee₁ : (B i).edgeSet := ⟨e₁, SimpleGraph.mem_edgeFinset.mp
          ((SimpleGraph.mem_incident (B i) v.1 e₁).mp he₁).1⟩
        let ee₂ : (B i).edgeSet := ⟨e₂, SimpleGraph.mem_edgeFinset.mp
          ((SimpleGraph.mem_incident (B i) v.1 e₂).mp he₂).1⟩
        have hs := D.copy_sigma_injective (show D.copy i ee₁ = D.copy i ee₂ from h)
        have heq : ee₁ = ee₂ := by
          have h' : (⟨i, ee₁⟩ : Σ j, (B j).edgeSet) = ⟨i, ee₂⟩ := hs
          have hsecond := (Sigma.ext_iff.mp h').2
          exact eq_of_heq hsecond
        exact congrArg Subtype.val heq
      have hsurj (e : Sym2 (PrismSubstitutionVertex V d)) (he : e ∈ target) :
          ∃ a, ∃ ha : a ∈ source, image a ha = e := by
        have heEdge : e ∈ G.edgeFinset := (SimpleGraph.mem_incident G _ e).mp he |>.1
        have heSubtype : e ∈ G.edgeSet := SimpleGraph.mem_edgeFinset.mp heEdge
        let f := D.edgeCopy.symm ⟨e, heSubtype⟩
        have hcopy : (D.edgeCopy f).val = e := congrArg Subtype.val
          (D.edgeCopy.apply_symm_apply ⟨e, heSubtype⟩)
        have hvertex : (Sum.inr ⟨i, v⟩ : PrismSubstitutionVertex V d) ∈ e :=
          (SimpleGraph.mem_incident G _ e).mp he |>.2
        have hpiece : (Sum.inr ⟨i, v⟩ : PrismSubstitutionVertex V d) ∈
            (D.edgeCopy f).val := by rw [hcopy]; exact hvertex
        obtain ⟨q, hf, hva⟩ := (D.piece_inc i v f).mp hpiece
        refine ⟨q.val, ?_, ?_⟩
        · exact (SimpleGraph.mem_incident (B i) v.1 q.val).mpr
            ⟨SimpleGraph.mem_edgeFinset.mpr q.property, hva⟩
        ·
          change D.copy i q = e
          rw [hf] at hcopy
          exact hcopy
      have hcard : source.card = target.card := Finset.card_bij image himage hinj hsurj
      change target.card = 3
      rw [← hcard]
      exact (SimpleGraph.isCubic_iff_incident_card_eq_three (B i)).mp (hBC i) v.1
  | inl y =>
      let target : Finset (Sym2 (PrismSubstitutionVertex V d)) := SimpleGraph.incident G (Sum.inl y)
      let image (c : Fin 3) (_hc : c ∈ (Finset.univ : Finset (Fin 3))) : Sym2 (PrismSubstitutionVertex V d) :=
        D.copy ((D.join c).symm y) (D.portEdge ((D.join c).symm y) c)
      have himage (c : Fin 3) (hc : c ∈ (Finset.univ : Finset (Fin 3))) : image c hc ∈ target := by
        apply (SimpleGraph.mem_incident G (Sum.inl y) (image c hc)).mpr
        constructor
        · exact SimpleGraph.mem_edgeFinset.mpr
            (D.edgeCopy ⟨(D.join c).symm y, D.portEdge ((D.join c).symm y) c⟩).property
        · exact (D.outer_inc y ⟨(D.join c).symm y, D.portEdge ((D.join c).symm y) c⟩).mpr
            ⟨c, rfl⟩
      have hinj (c₁ : Fin 3) (hc₁ : c₁ ∈ (Finset.univ : Finset (Fin 3)))
          (c₂ : Fin 3) (hc₂ : c₂ ∈ (Finset.univ : Finset (Fin 3)))
          (h : image c₁ hc₁ = image c₂ hc₂) : c₁ = c₂ := by
        have hs := D.copy_sigma_injective (show
          D.copy ((D.join c₁).symm y) (D.portEdge ((D.join c₁).symm y) c₁) =
          D.copy ((D.join c₂).symm y) (D.portEdge ((D.join c₂).symm y) c₂) from h)
        have hcol := congrArg (fun f : Σ i, (B i).edgeSet =>
          SnarkBounds.attachmentColor (B := B) (d := d) D.port f.1 f.2) hs
        have hcolor₁ : SnarkBounds.attachmentColor (B := B) (d := d) D.port
            ((D.join c₁).symm y) (D.portEdge ((D.join c₁).symm y) c₁) = c₁ := by
          simp [SnarkBounds.attachmentColor, portEdge,
            (D.port ((D.join c₁).symm y) c₁).property]
        have hcolor₂ : SnarkBounds.attachmentColor (B := B) (d := d) D.port
            ((D.join c₂).symm y) (D.portEdge ((D.join c₂).symm y) c₂) = c₂ := by
          simp [SnarkBounds.attachmentColor, portEdge,
            (D.port ((D.join c₂).symm y) c₂).property]
        rw [hcolor₁, hcolor₂] at hcol
        exact hcol
      have hsurj (e : Sym2 (PrismSubstitutionVertex V d)) (he : e ∈ target) :
          ∃ c, ∃ hc : c ∈ (Finset.univ : Finset (Fin 3)), image c hc = e := by
        have hmem : (Sum.inl y : PrismSubstitutionVertex V d) ∈ e :=
          (SimpleGraph.mem_incident G (Sum.inl y) e).mp he |>.2
        let f := D.edgeCopy.symm ⟨e, (SimpleGraph.mem_edgeFinset.mp
          ((SimpleGraph.mem_incident G (Sum.inl y) e).mp he).1)⟩
        have hcopy : (D.edgeCopy f).val = e := by
          change (D.edgeCopy (D.edgeCopy.symm ⟨e,
            SimpleGraph.mem_edgeFinset.mp ((SimpleGraph.mem_incident G (Sum.inl y) e).mp he).1⟩)).val = e
          exact congrArg Subtype.val (D.edgeCopy.apply_symm_apply ⟨e,
            SimpleGraph.mem_edgeFinset.mp ((SimpleGraph.mem_incident G (Sum.inl y) e).mp he).1⟩)
        have houter : (Sum.inl y : PrismSubstitutionVertex V d) ∈ (D.edgeCopy f).val := by
          rw [hcopy]
          exact hmem
        obtain ⟨c, hf⟩ := (D.outer_inc y f).mp houter
        refine ⟨c, Finset.mem_univ _, ?_⟩
        change D.copy ((D.join c).symm y) (D.portEdge ((D.join c).symm y) c) = e
        rw [hf] at hcopy
        exact hcopy
      have hcard : (Finset.univ : Finset (Fin 3)).card = target.card :=
        Finset.card_bij image himage hinj hsurj
      rw [← hcard]
      simp

end SnarkBounds.PrismSubstitution
