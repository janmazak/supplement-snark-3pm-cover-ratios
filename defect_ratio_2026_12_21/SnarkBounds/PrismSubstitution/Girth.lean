module

public import SnarkBounds.CC4SevenQGirth
public import SnarkBounds.PrismSubstitution.Endpoints
public import SnarkBounds.PrismSubstitution.Construction

@[expose] public section

open SimpleGraph

namespace SnarkBounds.PrismSubstitution

variable {I : Type*}
variable {V : I → Type*}
variable {B : (i : I) → SimpleGraph (V i)}
variable {d : (i : I) → V i}
variable {G : SimpleGraph (PrismSubstitutionVertex V d)}

private theorem no_triangle_of_egirth {W : Type*} (H : SimpleGraph W)
    (hg : (5 : ℕ∞) ≤ H.egirth) :
    ∀ a b c : W, ¬ (H.Adj a b ∧ H.Adj b c ∧ H.Adj c a) := by
  intro a b c h
  obtain ⟨hab, hbc, hca⟩ := h
  let w : H.Walk a a := Walk.cons hab (Walk.cons hbc (Walk.cons hca Walk.nil))
  have hw : w.IsCycle := by
    dsimp [w]
    rw [Walk.cons_isCycle_iff]
    have hba : b ≠ a := hab.ne.symm
    have hcb : c ≠ b := hbc.ne.symm
    have hac : a ≠ c := hca.ne.symm
    have hbc' : b ≠ c := hbc.ne
    have hca' : c ≠ a := hca.ne
    constructor
    · rw [Walk.isPath_def]
      simp_all [Walk.support]
    · simp_all [Walk.edges]
  have hlen : w.length = 3 := by simp [w]
  have hle := hw.egirth_le_length
  rw [hlen] at hle
  have : (5 : ℕ∞) ≤ 3 := hg.trans hle
  norm_num at this

private theorem no_four_of_egirth {W : Type*} (H : SimpleGraph W)
    (hg : (5 : ℕ∞) ≤ H.egirth) :
    ∀ a b c d : W, a ≠ c → b ≠ d →
      ¬ (H.Adj a b ∧ H.Adj b c ∧ H.Adj c d ∧ H.Adj d a) := by
  intro a b c d hac hbd h
  obtain ⟨hab, hbc, hcd, hda⟩ := h
  let w : H.Walk a a := Walk.cons hab (Walk.cons hbc (Walk.cons hcd (Walk.cons hda Walk.nil)))
  have hw : w.IsCycle := by
    dsimp [w]
    rw [Walk.cons_isCycle_iff]
    have hba : b ≠ a := hab.ne.symm
    have hcb : c ≠ b := hbc.ne.symm
    have hdc : d ≠ c := hcd.ne.symm
    have had : a ≠ d := hda.ne.symm
    have hca' : c ≠ a := hac.symm
    have hdb : d ≠ b := hbd.symm
    have hbc' : b ≠ c := hbc.ne
    have hcd' : c ≠ d := hcd.ne
    have hda' : d ≠ a := hda.ne
    constructor
    · rw [Walk.isPath_def]
      simp_all [Walk.support]
    · simp_all [Walk.edges]
  have hlen : w.length = 4 := by simp [w]
  have hle := hw.egirth_le_length
  rw [hlen] at hle
  have : (5 : ℕ∞) ≤ 4 := hg.trans hle
  norm_num at this

/-- The inclusion of a surviving piece into the substituted graph. -/
def survivingHom (D : PrismSubstitution B d G) (i : I) :
    (B i).induce {v | v ≠ d i} →g G where
  toFun x := Sum.inr ⟨i, x⟩
  map_rel' := by
    intro x y hxy
    have hB : (B i).Adj x.val y.val := (SimpleGraph.induce_adj.mp hxy)
    let e : (B i).edgeSet := ⟨s(x.val, y.val), (SimpleGraph.mem_edgeSet (B i)).mpr hB⟩
    have hcopy := D.copy_link_eq_pair i x y e rfl
    apply (SimpleGraph.mem_edgeSet G).mp
    rw [← hcopy]
    exact (D.edgeCopy ⟨i, e⟩).property

private theorem inner_adj_same_piece
    (D : PrismSubstitution B d G) {i j : I}
    {u : {v : V i // v ≠ d i}} {v : {v : V j // v ≠ d j}}
    (h : G.Adj (Sum.inr ⟨i, u⟩) (Sum.inr ⟨j, v⟩)) : i = j := by
  let edge : Sym2 (PrismSubstitutionVertex V d) := s(Sum.inr ⟨i, u⟩, Sum.inr ⟨j, v⟩)
  have he : edge ∈ G.edgeSet := by
    exact (SimpleGraph.mem_edgeSet G).mpr h
  let f := D.edgeCopy.symm ⟨edge, he⟩
  have hcopy : (D.edgeCopy f).val = edge := congrArg Subtype.val (D.edgeCopy.apply_symm_apply ⟨edge, he⟩)
  have hu : (Sum.inr ⟨i, u⟩ : PrismSubstitutionVertex V d) ∈ (D.edgeCopy f).val := by
    rw [hcopy]
    simp [edge]
  have hv : (Sum.inr ⟨j, v⟩ : PrismSubstitutionVertex V d) ∈ (D.edgeCopy f).val := by
    rw [hcopy]
    simp [edge]
  obtain ⟨e₁, hf₁, _⟩ := (D.piece_inc i u f).mp hu
  obtain ⟨e₂, hf₂, _⟩ := (D.piece_inc j v f).mp hv
  exact congrArg Sigma.fst (hf₁.symm.trans hf₂)

private theorem inner_adj_local
    (D : PrismSubstitution B d G) {i : I}
    {u v : {v : V i // v ≠ d i}}
    (hAdj : G.Adj (Sum.inr ⟨i, u⟩) (Sum.inr ⟨i, v⟩)) : (B i).Adj u.val v.val := by
  let edge : Sym2 (PrismSubstitutionVertex V d) := s(Sum.inr ⟨i, u⟩, Sum.inr ⟨i, v⟩)
  have he : edge ∈ G.edgeSet := (SimpleGraph.mem_edgeSet G).mpr hAdj
  let f := D.edgeCopy.symm ⟨edge, he⟩
  have hcopy : (D.edgeCopy f).val = edge := congrArg Subtype.val (D.edgeCopy.apply_symm_apply ⟨edge, he⟩)
  have hu : (Sum.inr ⟨i, u⟩ : PrismSubstitutionVertex V d) ∈ (D.edgeCopy f).val := by
    rw [hcopy]
    simp [edge]
  have hv : (Sum.inr ⟨i, v⟩ : PrismSubstitutionVertex V d) ∈ (D.edgeCopy f).val := by
    rw [hcopy]
    simp [edge]
  obtain ⟨e, hf, hu'⟩ := (D.piece_inc i u f).mp hu
  have hv' : v.val ∈ e.val := by
    have hsrc : f = ⟨i, e⟩ := hf
    have hpiece := (D.piece_inc i v f).mp hv
    obtain ⟨q, hq, hqv⟩ := hpiece
    have hsrc' := hf.symm.trans hq
    have hqeq : e = q := by
      exact eq_of_heq (Sigma.ext_iff.mp hsrc').2
    simpa [hqeq] using hqv
  have hne : u.val ≠ v.val := by
    intro huv
    have huv' : u = v := Subtype.ext huv
    have hvertices : (Sum.inr (⟨i, u⟩ : Σ j, {v : V j // v ≠ d j}) : PrismSubstitutionVertex V d) =
        Sum.inr (⟨i, v⟩ : Σ j, {v : V j // v ≠ d j}) :=
      congrArg (fun x : {v : V i // v ≠ d i} =>
        (Sum.inr (⟨i, x⟩ : Σ j, {v : V j // v ≠ d j}) : PrismSubstitutionVertex V d)) huv'
    exact hAdj.ne hvertices
  have hpair : e.val = s(u.val, v.val) := (Sym2.mem_and_mem_iff hne).mp ⟨hu', hv'⟩
  have hp : s(u.val, v.val) ∈ (B i).edgeSet := by rw [← hpair]; exact e.property
  exact (SimpleGraph.mem_edgeSet (B i)).mp hp

private theorem outer_adj_inner_color
    (D : PrismSubstitution B d G) {y : I} {i : I} {v : {v : V i // v ≠ d i}}
    (h : G.Adj (Sum.inl y) (Sum.inr ⟨i, v⟩)) :
    ∃ c : Fin 3, y = D.join c i ∧ v = D.innerEnd i c := by
  let edge : Sym2 (PrismSubstitutionVertex V d) := s(Sum.inl y, Sum.inr ⟨i, v⟩)
  have he : edge ∈ G.edgeSet := (SimpleGraph.mem_edgeSet G).mpr h
  let f := D.edgeCopy.symm ⟨edge, he⟩
  have hcopy : (D.edgeCopy f).val = edge := congrArg Subtype.val (D.edgeCopy.apply_symm_apply ⟨edge, he⟩)
  have hy : (Sum.inl y : PrismSubstitutionVertex V d) ∈ (D.edgeCopy f).val := by
    rw [hcopy]
    simp [edge]
  have hv : (Sum.inr ⟨i, v⟩ : PrismSubstitutionVertex V d) ∈ (D.edgeCopy f).val := by
    rw [hcopy]
    simp [edge]
  obtain ⟨c, hf⟩ := (D.outer_inc y f).mp hy
  obtain ⟨e, hfe, hv'⟩ := (D.piece_inc i v f).mp hv
  have hsource : (⟨i, e⟩ : Σ j, (B j).edgeSet) =
      ⟨(D.join c).symm y, D.portEdge ((D.join c).symm y) c⟩ :=
    hfe.symm.trans hf
  have hindex : i = (D.join c).symm y := congrArg Sigma.fst hsource
  have himage : D.copy ((D.join c).symm y) (D.portEdge ((D.join c).symm y) c) =
      D.copy i e := congrArg (fun g : Σ j, (B j).edgeSet => D.copy g.1 g.2) hsource.symm
  have hcopy' : D.copy i e = edge := by
    unfold PrismSubstitution.copy
    rw [← hfe]
    exact hcopy
  have hport : D.copy ((D.join c).symm y) (D.portEdge ((D.join c).symm y) c) =
      s(Sum.inl y, Sum.inr ⟨i, v⟩) := himage.trans hcopy'
  have hcanon := D.copy_port_eq_pair ((D.join c).symm y) c
  have hvertex : (Sum.inr (⟨i, v⟩ : Σ j, {v : V j // v ≠ d j}) : PrismSubstitutionVertex V d) ∈
      s(Sum.inl ((D.join c) ((D.join c).symm y)),
        Sum.inr (⟨(D.join c).symm y, D.innerEnd ((D.join c).symm y) c⟩ :
          Σ j, {v : V j // v ≠ d j})) := by
    rw [← hcanon, hport]
    simp
  have hval : (Sum.inr (⟨i, v⟩ : Σ j, {v : V j // v ≠ d j}) : PrismSubstitutionVertex V d) =
      Sum.inr (⟨(D.join c).symm y, D.innerEnd ((D.join c).symm y) c⟩ :
        Σ j, {v : V j // v ≠ d j}) := by
    rcases (Sym2.mem_iff.mp hvertex) with h | h
    · cases h
    · exact h
  have hpair := Sum.inr.inj hval
  have hindex' : i = (D.join c).symm y := congrArg Sigma.fst hpair
  have hinner : HEq (D.innerEnd ((D.join c).symm y) c) (D.innerEnd i c) := by
    cases hindex'
    rfl
  have hvEq : v = D.innerEnd i c :=
    eq_of_heq (HEq.trans (Sigma.ext_iff.mp hpair).2 hinner)
  refine ⟨c, ?_, ?_⟩
  · calc
      y = (D.join c) ((D.join c).symm y) := (Equiv.apply_symm_apply (D.join c) y).symm
      _ = (D.join c) i := congrArg (D.join c) hindex'.symm
  · exact hvEq

private theorem outer_adj_same_piece_unique
    (D : PrismSubstitution B d G) (hjoin : ∀ i, Function.Injective (fun c => D.join c i))
    {y : I} {i : I} {u v : {v : V i // v ≠ d i}}
    (hu : G.Adj (Sum.inl y) (Sum.inr ⟨i, u⟩))
    (hv : G.Adj (Sum.inl y) (Sum.inr ⟨i, v⟩)) : u = v := by
  obtain ⟨c, hyc, huc⟩ := D.outer_adj_inner_color hu
  obtain ⟨c', hyc', hvc⟩ := D.outer_adj_inner_color hv
  have hcc : c = c' := hjoin i (by
    calc
      D.join c i = y := hyc.symm
      _ = D.join c' i := hyc')
  calc
    u = D.innerEnd i c := huc
    _ = D.innerEnd i c' := congrArg (D.innerEnd i) hcc
    _ = v := hvc.symm

private theorem inner_adj_outer_unique
    (D : PrismSubstitution B d G)
    {i : I} {v : {v : V i // v ≠ d i}} {y z : I}
    (hy : G.Adj (Sum.inl y) (Sum.inr ⟨i, v⟩))
    (hz : G.Adj (Sum.inl z) (Sum.inr ⟨i, v⟩)) : y = z := by
  obtain ⟨c, hyc, hvc⟩ := D.outer_adj_inner_color hy
  obtain ⟨c', hzc, hvc'⟩ := D.outer_adj_inner_color hz
  have hend : D.innerEnd i c = D.innerEnd i c' := hvc.symm.trans hvc'
  have hedge : D.portEdge i c = D.portEdge i c' := by
    apply Subtype.ext
    rw [D.portEdge_eq_pair, D.portEdge_eq_pair, hend]
  have hcc := D.portEdge_injective i hedge
  calc
    y = D.join c i := hyc
    _ = D.join c' i := congrArg (fun q => D.join q i) hcc
    _ = z := hzc.symm

private theorem no_outer_outer
    (D : PrismSubstitution B d G) (y z : I) :
    ¬ G.Adj (Sum.inl y) (Sum.inl z) := by
  intro h
  let edge : Sym2 (PrismSubstitutionVertex V d) := s(Sum.inl y, Sum.inl z)
  have he : edge ∈ G.edgeSet := (SimpleGraph.mem_edgeSet G).mpr h
  let f := D.edgeCopy.symm ⟨edge, he⟩
  have hcopy : (D.edgeCopy f).val = edge := congrArg Subtype.val (D.edgeCopy.apply_symm_apply ⟨edge, he⟩)
  have hy : (Sum.inl y : PrismSubstitutionVertex V d) ∈ (D.edgeCopy f).val := by
    rw [hcopy]
    simp [edge]
  obtain ⟨c, hf⟩ := (D.outer_inc y f).mp hy
  have himage : D.copy ((D.join c).symm y) (D.portEdge ((D.join c).symm y) c) = edge := by
    have hcopy' : D.copy ((D.join c).symm y) (D.portEdge ((D.join c).symm y) c) = D.copy f.1 f.2 :=
      congrArg (fun g : Σ j, (B j).edgeSet => D.copy g.1 g.2) hf.symm
    unfold PrismSubstitution.copy at hcopy'
    exact hcopy'.trans hcopy
  have hcanon := D.copy_port_eq_pair ((D.join c).symm y) c
  have hcanonEq : s(Sum.inl ((D.join c) ((D.join c).symm y)),
      Sum.inr (⟨(D.join c).symm y, D.innerEnd ((D.join c).symm y) c⟩ :
        Σ j, {v : V j // v ≠ d j})) = edge := hcanon.symm.trans himage
  have hinner : (Sum.inr (⟨(D.join c).symm y,
      D.innerEnd ((D.join c).symm y) c⟩ : Σ j, {v : V j // v ≠ d j}) :
      PrismSubstitutionVertex V d) ∈ edge := by
    rw [← hcanonEq]
    simp
  have hnot : (Sum.inr (⟨(D.join c).symm y,
      D.innerEnd ((D.join c).symm y) c⟩ : Σ j, {v : V j // v ≠ d j}) :
      PrismSubstitutionVertex V d) ∉ s(Sum.inl y, Sum.inl z) := by
    simp
  exact hnot hinner

private theorem no_triangle_substitution
    (D : PrismSubstitution B d G)
    (hjoin : ∀ i, Function.Injective (fun c => D.join c i))
    (hlocal : ∀ i, (5 : ℕ∞) ≤ (B i).egirth) :
    ∀ a b c : PrismSubstitutionVertex V d,
      ¬ (G.Adj a b ∧ G.Adj b c ∧ G.Adj c a) := by
  intro a b c h
  obtain ⟨hab, hbc, hca⟩ := h
  rcases a with yA | ⟨iA, uA⟩ <;>
    rcases b with yB | ⟨iB, uB⟩ <;>
    rcases c with yC | ⟨iC, uC⟩
  · exact D.no_outer_outer yA yB hab
  · exact D.no_outer_outer yA yB hab
  · have hsame := D.inner_adj_outer_unique hab hbc.symm
    subst yC
    exact hca.ne rfl
  · have hpiece := D.inner_adj_same_piece hbc
    subst iC
    have hEq := D.outer_adj_same_piece_unique hjoin hab hca.symm
    subst uC
    exact hbc.ne rfl
  · exact D.no_outer_outer yB yC hbc
  · have hpiece := D.inner_adj_same_piece hca
    subst iC
    have hEq := D.outer_adj_same_piece_unique hjoin hab.symm hbc
    subst uC
    exact hca.ne rfl
  · have hpiece := D.inner_adj_same_piece hab
    subst iB
    have hEq := D.outer_adj_same_piece_unique hjoin hca hbc.symm
    subst uB
    exact hab.ne rfl
  · have hpiece₁ := D.inner_adj_same_piece hab
    subst iB
    have hpiece₂ := D.inner_adj_same_piece hbc
    subst iC
    exact no_triangle_of_egirth (B iA) (hlocal iA) uA.val uB.val uC.val
      ⟨D.inner_adj_local hab, D.inner_adj_local hbc, D.inner_adj_local hca⟩

private theorem no_four_outer_first
    (D : PrismSubstitution B d G)
    (hjoin : ∀ i, Function.Injective (fun c => D.join c i))
    {y : I} {b c d' : PrismSubstitutionVertex V d}
    (hac : Sum.inl y ≠ c) (hbd : b ≠ d')
    (h : G.Adj (Sum.inl y) b ∧ G.Adj b c ∧ G.Adj c d' ∧ G.Adj d' (Sum.inl y)) :
    False := by
  rcases b with yB | ⟨iB, uB⟩
  · exact D.no_outer_outer y yB h.1
  rcases d' with yD | ⟨iD, uD⟩
  · exact D.no_outer_outer yD y h.2.2.2
  rcases c with yC | ⟨iC, uC⟩
  · have hyc := D.inner_adj_outer_unique h.1 h.2.1.symm
    exact hac (congrArg Sum.inl hyc)
  · have hpiece₁ := D.inner_adj_same_piece h.2.1
    subst iC
    have hpiece₂ := D.inner_adj_same_piece h.2.2.1
    subst iD
    have heq := D.outer_adj_same_piece_unique hjoin h.1 h.2.2.2.symm
    exact hbd (congrArg (fun v => Sum.inr (⟨iB, v⟩ : Σ j, {v : V j // v ≠ d j})) heq)

private theorem no_four_substitution
    (D : PrismSubstitution B d G)
    (hjoin : ∀ i, Function.Injective (fun c => D.join c i))
    (hlocal : ∀ i, (5 : ℕ∞) ≤ (B i).egirth) :
    ∀ a b c d' : PrismSubstitutionVertex V d, a ≠ c → b ≠ d' →
      ¬ (G.Adj a b ∧ G.Adj b c ∧ G.Adj c d' ∧ G.Adj d' a) := by
  intro a b c d' hac hbd h
  rcases a with yA | ⟨iA, uA⟩
  · exact D.no_four_outer_first hjoin hac hbd h
  · rcases b with yB | ⟨iB, uB⟩
    · apply D.no_four_outer_first hjoin hbd hac.symm
      exact ⟨h.2.1, h.2.2.1, h.2.2.2, h.1⟩
    · rcases c with yC | ⟨iC, uC⟩
      · apply D.no_four_outer_first hjoin hac.symm hbd.symm
        exact ⟨h.2.2.1, h.2.2.2, h.1, h.2.1⟩
      · rcases d' with yD | ⟨iD, uD⟩
        · apply D.no_four_outer_first hjoin hbd.symm hac
          exact ⟨h.2.2.2, h.1, h.2.1, h.2.2.1⟩
        · have hp₁ := D.inner_adj_same_piece h.1
          subst iB
          have hp₂ := D.inner_adj_same_piece h.2.1
          subst iC
          have hp₃ := D.inner_adj_same_piece h.2.2.1
          subst iD
          have hac' : uA.val ≠ uC.val := by
            intro huv
            apply hac
            exact congrArg (fun v => Sum.inr (⟨iA, v⟩ : Σ j, {v : V j // v ≠ d j}))
              (Subtype.ext huv)
          have hbd' : uB.val ≠ uD.val := by
            intro huv
            apply hbd
            exact congrArg (fun v => Sum.inr (⟨iA, v⟩ : Σ j, {v : V j // v ≠ d j}))
              (Subtype.ext huv)
          exact no_four_of_egirth (B iA) (hlocal iA) uA.val uB.val uC.val uD.val hac' hbd'
            ⟨D.inner_adj_local h.1, D.inner_adj_local h.2.1,
              D.inner_adj_local h.2.2.1, D.inner_adj_local h.2.2.2⟩

/-- If every piece has girth at least five and the three joining neighbors of each
piece are distinct, a surviving five-cycle remains a shortest cycle after substitution. -/
theorem girth_eq_five
    (D : PrismSubstitution B d G)
    (hjoin : ∀ i, Function.Injective (fun c => D.join c i))
    (hlocal : ∀ i, (5 : ℕ∞) ≤ (B i).egirth)
    (i : I) {v : {v : V i // v ≠ d i}}
    (w : ((B i).induce {v | v ≠ d i}).Walk v v)
    (hw : w.IsCycle) (hlen : w.length = 5) : G.girth = 5 := by
  have h3 := no_triangle_substitution D hjoin hlocal
  have h4 := no_four_substitution D hjoin hlocal
  let f := D.survivingHom i
  have hf : Function.Injective f := by
    intro x y h
    change Sum.inr (⟨i, x⟩ : Σ j, {v : V j // v ≠ d j}) =
      Sum.inr (⟨i, y⟩ : Σ j, {v : V j // v ≠ d j}) at h
    exact eq_of_heq (Sigma.ext_iff.mp (Sum.inr.inj h)).2
  let wG := w.map f
  have hwG : wG.IsCycle := hw.map hf
  have hlenG : wG.length = 5 := by simp [wG, hlen]
  exact SnarkBounds.girth_eq_five_of_cycle G h3 h4 wG hwG hlenG

end SnarkBounds.PrismSubstitution
