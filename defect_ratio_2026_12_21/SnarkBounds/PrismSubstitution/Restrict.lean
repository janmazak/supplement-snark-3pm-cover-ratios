module

public import SnarkBounds.PrismSubstitution.Model
public import SnarkBounds.BoundaryMembership
public import SnarkBounds.PrismSubstitution.Endpoints

@[expose] public section

open Finset SimpleGraph

namespace SnarkBounds

namespace PrismSubstitution

variable {I : Type*} [Fintype I] [DecidableEq I]
  {V : I → Type*} [∀ i, Fintype (V i)] [∀ i, DecidableEq (V i)]
  {B : (i : I) → SimpleGraph (V i)} {d : (i : I) → V i}
  {G : SimpleGraph (PrismSubstitutionVertex V d)}
  [∀ i, DecidableRel (B i).Adj] [DecidableRel G.Adj]

/-- The surviving vertices that came from block `i`. -/
def pieceShore (_D : PrismSubstitution B d G) (i : I) : Finset (PrismSubstitutionVertex V d) :=
  Finset.univ.image fun v : {v : V i // v ≠ d i} => Sum.inr ⟨i, v⟩

omit [Fintype I] [(i : I) → DecidableRel (B i).Adj] [DecidableRel G.Adj] in
@[simp] lemma mem_pieceShore (D : PrismSubstitution B d G) (i : I)
    (x : PrismSubstitutionVertex V d) :
    x ∈ D.pieceShore i ↔ ∃ v : {v : V i // v ≠ d i}, x = Sum.inr ⟨i, v⟩ := by
  simp only [pieceShore, Finset.mem_image, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨v, rfl⟩
    exact ⟨v, rfl⟩
  · rintro ⟨v, rfl⟩
    exact ⟨v, rfl⟩

omit [Fintype I] [(i : I) → DecidableRel (B i).Adj] [DecidableRel G.Adj] in
lemma pieceShore_card (D : PrismSubstitution B d G) (i : I) :
    (D.pieceShore i).card + 1 = Fintype.card (V i) := by
  classical
  rw [pieceShore, Finset.card_image_of_injective _ (fun a b h => by
    cases h
    rfl), Finset.card_univ]
  rw [Fintype.card_subtype_compl (p := fun v : V i => v = d i)]
  have hcard : Fintype.card {v : V i // v = d i} = 1 :=
    Fintype.card_subtype_eq (d i)
  rw [hcard]
  exact Nat.sub_add_cancel (Fintype.card_pos_iff.mpr ⟨d i⟩)

omit [Fintype I] [(i : I) → DecidableRel (B i).Adj] [DecidableRel G.Adj] in
lemma pieceShore_crossing_edge_mem (D : PrismSubstitution B d G) (i : I)
    {u v : PrismSubstitutionVertex V d} (huv : G.Adj u v)
    (hu : u ∈ D.pieceShore i) (hv : v ∉ D.pieceShore i) :
    s(u, v) ∈ (Finset.univ : Finset (Fin 3)).image
      (fun c => D.copy i (D.portEdge i c)) := by
  classical
  rcases (mem_pieceShore D i u).mp hu with ⟨x, rfl⟩
  let f := D.edgeCopy.symm ⟨s(Sum.inr ⟨i, x⟩, v), huv⟩
  have hf : D.edgeCopy f = ⟨s(Sum.inr ⟨i, x⟩, v), huv⟩ := Equiv.apply_symm_apply _ _
  have hpiece := (D.piece_inc i x f).mp (by rw [hf]; simp)
  obtain ⟨e, hfe, hxe⟩ := hpiece
  cases v with
  | inl y =>
      have houter := (D.outer_inc y f).mp (by rw [hf]; simp)
      obtain ⟨c, hfc⟩ := houter
      have hsigma : (⟨(D.join c).symm y, (D.port ((D.join c).symm y) c).val⟩ :
          Σ j, (B j).edgeSet) = ⟨i, e⟩ := hfc.symm.trans hfe
      have hcopy : D.copy i e = s(Sum.inr ⟨i, x⟩, Sum.inl y) := by
        calc
          D.copy i e = (D.edgeCopy ⟨i, e⟩).val := rfl
          _ = (D.edgeCopy f).val := congrArg (fun g : Σ j, (B j).edgeSet =>
            (D.edgeCopy g).val) hfe.symm
          _ = s(Sum.inr ⟨i, x⟩, Sum.inl y) := congrArg Subtype.val hf
      have hcopy' : D.copy i e = s(Sum.inl y, Sum.inr ⟨i, x⟩) := by
        rw [hcopy, Sym2.eq_swap]
      have hportCopy : D.copy i (D.portEdge i c) = D.copy i e := by
        have hidx : (D.join c).symm y = i := congrArg Sigma.fst hsigma
        subst i
        change (D.edgeCopy ⟨(D.join c).symm y, D.portEdge ((D.join c).symm y) c⟩).val =
          (D.edgeCopy ⟨(D.join c).symm y, e⟩).val
        exact congrArg (fun g : Σ j, (B j).edgeSet => (D.edgeCopy g).val) hsigma
      refine Finset.mem_image.mpr ⟨c, Finset.mem_univ _, ?_⟩
      calc
        D.copy i (D.portEdge i c) = D.copy i e := hportCopy
        _ = s(Sum.inr ⟨i, x⟩, Sum.inl y) := hcopy
  | inr p =>
      obtain ⟨j, z⟩ := p
      have hz := (D.piece_inc j z f).mp (by rw [hf]; simp)
      obtain ⟨e', hfe', hze'⟩ := hz
      have hidx : i = j := congrArg Sigma.fst (hfe.symm.trans hfe')
      subst j
      exact False.elim (hv ((mem_pieceShore D i (Sum.inr ⟨i, z⟩)).mpr ⟨z, rfl⟩))

omit [(i : I) → DecidableRel (B i).Adj] in
lemma pieceShore_boundary_eq (D : PrismSubstitution B d G) (i : I) :
    SimpleGraph.edgeBoundary G (D.pieceShore i) =
      (Finset.univ : Finset (Fin 3)).image (fun c => D.copy i (D.portEdge i c)) := by
  classical
  ext edge
  induction edge using Sym2.ind with
  | h u v =>
      change (s(u, v) ∈ SimpleGraph.edgeBoundary G (D.pieceShore i)) ↔
        s(u, v) ∈ (Finset.univ : Finset (Fin 3)).image _
      constructor
      · intro h
        rcases (SnarkBounds.pair_mem_boundary_iff_adj G (D.pieceShore i) u v).mp h with
          ⟨huv, hcross⟩
        rcases hcross with ⟨hu, hv⟩ | ⟨hv, hu⟩
        · exact pieceShore_crossing_edge_mem D i huv hu hv
        · have hswap := pieceShore_crossing_edge_mem D i huv.symm hv hu
          simpa only [Sym2.eq_swap] using hswap
      · intro h
        obtain ⟨c, -, hEq⟩ := Finset.mem_image.mp h
        have hmem : D.copy i (D.portEdge i c) ∈
            SimpleGraph.edgeBoundary G (D.pieceShore i) := by
          rw [D.copy_port_eq_pair]
          apply (SnarkBounds.pair_mem_boundary_iff_adj G (D.pieceShore i)
            (Sum.inl (D.join c i)) (Sum.inr ⟨i, D.innerEnd i c⟩)).mpr
          refine ⟨?_, Or.inr ⟨?_, ?_⟩⟩
          · change s(Sum.inl (D.join c i), Sum.inr ⟨i, D.innerEnd i c⟩) ∈ G.edgeSet
            rw [← D.copy_port_eq_pair]
            exact (D.edgeCopy ⟨i, D.portEdge i c⟩).property
          · exact (mem_pieceShore D i _).mpr ⟨D.innerEnd i c, rfl⟩
          · simp [mem_pieceShore]
        rw [hEq] at hmem
        exact hmem

omit [(i : I) → DecidableRel (B i).Adj] in
lemma pieceShore_boundary_card (D : PrismSubstitution B d G) (i : I) :
    (SimpleGraph.edgeBoundary G (D.pieceShore i)).card = 3 := by
  rw [pieceShore_boundary_eq]
  rw [Finset.card_image_of_injective _]
  · simp
  · intro c c' h
    have h' := D.edgeCopy.injective (Subtype.ext h)
    apply D.portEdge_injective i
    have hval : (D.port i c).val = (D.port i c').val := by
      have hpair := (Sigma.mk.inj_iff.mp h').2
      exact eq_of_heq hpair
    exact hval

lemma selectedPort_exists (D : PrismSubstitution B d G)
    (hB : ∀ i, (B i).IsCubic) (M : Cubic.Matching.PerfectMatchingEdges G)
    (i : I) :
    ∃ c : Fin 3, D.copy i (D.portEdge i c) ∈ M.val := by
  classical
  have hC : SnarkBounds.IsCubic (B i) := by
    intro v
    rw [SimpleGraph.incident_card_eq_degree]
    exact hB i v
  have hEven : Even (Fintype.card (V i)) := SnarkBounds.even_card_of_cubic (B i) hC
  rcases hEven with ⟨k, hk⟩
  have hOdd : Odd (D.pieceShore i).card := by
    refine ⟨k - 1, ?_⟩
    have hc := pieceShore_card D i
    omega
  have hpos := SnarkBounds.crossingCard_pos_of_odd G M (D.pieceShore i) hOdd
  rw [SnarkBounds.crossingCard, pieceShore_boundary_eq] at hpos
  obtain ⟨e, he⟩ := Finset.card_pos.mp hpos
  rcases Finset.mem_inter.mp he with ⟨heM, heports⟩
  obtain ⟨c, -, hec⟩ := Finset.mem_image.mp heports
  exact ⟨c, hec ▸ heM⟩

omit [(i : I) → DecidableRel (B i).Adj] in
lemma selected_ports_same_outer_eq (D : PrismSubstitution B d G)
    (M : Cubic.Matching.PerfectMatchingEdges G) (i j : I) (c c' : Fin 3)
    (h1 : D.copy i (D.portEdge i c) ∈ M.val)
    (h2 : D.copy j (D.portEdge j c') ∈ M.val)
    (hy : D.join c i = D.join c' j) :
    D.copy i (D.portEdge i c) = D.copy j (D.portEdge j c') := by
  classical
  let y := D.join c i
  have hinc1 : Sum.inl y ∈ D.copy i (D.portEdge i c) := by
    rw [D.copy_port_eq_pair]
    simp [y]
  have hinc2 : Sum.inl y ∈ D.copy j (D.portEdge j c') := by
    rw [D.copy_port_eq_pair]
    simp [y, hy]
  obtain ⟨e, he⟩ := Finset.card_eq_one.mp (M.property.2 (Sum.inl y))
  have he1 : D.copy i (D.portEdge i c) ∈ M.val.filter (fun q => Sum.inl y ∈ q) :=
    Finset.mem_filter.mpr ⟨h1, hinc1⟩
  have he2 : D.copy j (D.portEdge j c') ∈ M.val.filter (fun q => Sum.inl y ∈ q) :=
    Finset.mem_filter.mpr ⟨h2, hinc2⟩
  rw [he] at he1 he2
  exact (Finset.mem_singleton.mp he1).trans (Finset.mem_singleton.mp he2).symm

noncomputable def chosenPortColor (D : PrismSubstitution B d G)
    (hB : ∀ i, (B i).IsCubic) (M : Cubic.Matching.PerfectMatchingEdges G)
    (i : I) : Fin 3 := Classical.choose (selectedPort_exists D hB M i)

lemma chosenPortColor_mem (D : PrismSubstitution B d G)
    (hB : ∀ i, (B i).IsCubic) (M : Cubic.Matching.PerfectMatchingEdges G)
    (i : I) : D.copy i (D.portEdge i (D.chosenPortColor hB M i)) ∈ M.val :=
  Classical.choose_spec (selectedPort_exists D hB M i)

theorem selectedPort_card_one (D : PrismSubstitution B d G)
    (hB : ∀ i, (B i).IsCubic) (M : Cubic.Matching.PerfectMatchingEdges G)
    (i : I) :
    ((Finset.univ : Finset (Fin 3)).filter
      fun c => D.copy i (D.portEdge i c) ∈ M.val).card = 1 := by
  classical
  let color := D.chosenPortColor hB M i
  have hmem := D.chosenPortColor_mem hB M i
  have hset : (Finset.univ : Finset (Fin 3)).filter
      (fun c => D.copy i (D.portEdge i c) ∈ M.val) = {color} := by
    ext c
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    constructor
    · intro hc
      let owner : I → I := fun j => D.join (D.chosenPortColor hB M j) j
      have hinj : Function.Injective owner := by
        intro a b hab
        have hcopy := selected_ports_same_outer_eq D M a b
          (D.chosenPortColor hB M a) (D.chosenPortColor hB M b)
          (D.chosenPortColor_mem hB M a) (D.chosenPortColor_mem hB M b) hab
        have hsigma := D.edgeCopy.injective (Subtype.ext hcopy)
        exact congrArg Sigma.fst hsigma
      have hsurj := Finite.surjective_of_injective hinj
      obtain ⟨j, hj⟩ := hsurj (D.join c i)
      have heq := selected_ports_same_outer_eq D M i j c (D.chosenPortColor hB M j)
        hc (D.chosenPortColor_mem hB M j) (hj.symm)
      have hsigma := D.edgeCopy.injective (Subtype.ext heq)
      have hidx : i = j := by simpa using congrArg Sigma.fst hsigma
      subst j
      have hval := (Sigma.mk.inj_iff.mp hsigma).2
      have hp : D.portEdge i c = D.portEdge i (D.chosenPortColor hB M i) := eq_of_heq hval
      exact D.portEdge_injective i hp
    · intro hc
      subst c
      exact hmem
  rw [hset]
  simp

/-- The local edges whose copies belong to a perfect matching of the
substituted graph. -/
noncomputable def restrictSubtypes (D : PrismSubstitution B d G)
    (M : Cubic.Matching.PerfectMatchingEdges G) (i : I) :
    Finset ((B i).edgeSet) := by
  classical
  exact Finset.univ.filter fun e => D.copy i e ∈ M.val

/-- Regard the restricted matching as a finset of edges. -/
noncomputable def restrictEdges (D : PrismSubstitution B d G)
    (M : Cubic.Matching.PerfectMatchingEdges G) (i : I) : Finset (Sym2 (V i)) := by
  classical
  exact (D.restrictSubtypes M i).image Subtype.val

lemma mem_restrictSubtypes (D : PrismSubstitution B d G)
    (M : Cubic.Matching.PerfectMatchingEdges G) (i : I) (e : (B i).edgeSet) :
    e ∈ D.restrictSubtypes M i ↔ D.copy i e ∈ M.val := by
  classical
  simp [restrictSubtypes]

lemma mem_restrictEdges (D : PrismSubstitution B d G)
    (M : Cubic.Matching.PerfectMatchingEdges G) (i : I) (e : (B i).edgeSet) :
    e.val ∈ D.restrictEdges M i ↔ D.copy i e ∈ M.val := by
  classical
  simp [restrictEdges, mem_restrictSubtypes]

lemma restricted_incident_card (D : PrismSubstitution B d G)
    (M : Cubic.Matching.PerfectMatchingEdges G) (i : I)
    (hport : ((Finset.univ : Finset (Fin 3)).filter
      fun c => D.copy i (D.portEdge i c) ∈ M.val).card = 1)
    (v : V i) :
    ((D.restrictSubtypes M i).filter fun e => v ∈ e.val).card = 1 := by
  classical
  by_cases hv : v = d i
  · subst v
    let P : Finset (Fin 3) := Finset.univ.filter
      fun c => D.copy i (D.portEdge i c) ∈ M.val
    have hP : P.card = 1 := by simpa [P] using hport
    have hset :
        (D.restrictSubtypes M i).filter (fun e => d i ∈ e.val) =
          P.image (fun c => (D.port i c).val) := by
      ext e
      simp only [Finset.mem_filter, Finset.mem_image]
      constructor
      · rintro ⟨heM, hed⟩
        let c := (D.port i).symm ⟨e, hed⟩
        refine ⟨c, ?_, ?_⟩
        · simp only [P, Finset.mem_filter, Finset.mem_univ, true_and]
          have heq : D.portEdge i c = e := congrArg Subtype.val (Equiv.apply_symm_apply _ _)
          rw [heq]
          exact (mem_restrictSubtypes D M i e).mp heM
        · exact congrArg Subtype.val (Equiv.apply_symm_apply _ _)
      · rintro ⟨c, hc, heq⟩
        have heq' : e = (D.port i c).val := heq.symm
        subst e
        refine ⟨?_, (D.port i c).property⟩
        exact (mem_restrictSubtypes D M i (D.portEdge i c)).mpr
          (Finset.mem_filter.mp hc).2
    have hinj : Function.Injective (fun c => (D.port i c).val) := by
      intro c c' h
      apply (D.port i).injective
      exact Subtype.ext h
    rw [hset, Finset.card_image_iff.mpr (fun a _ b _ hab => hinj hab), hP]
  · have hmatch :
        ((M.val.filter fun e => Sum.inr ⟨i, ⟨v, hv⟩⟩ ∈ e).card) = 1 :=
      M.property.2 (Sum.inr ⟨i, ⟨v, hv⟩⟩)
    obtain ⟨g, hg⟩ := Finset.card_eq_one.mp hmatch
    have hgm : g ∈ M.val.filter fun e => Sum.inr ⟨i, ⟨v, hv⟩⟩ ∈ e := by
      rw [hg]
      simp
    have hgm' := Finset.mem_filter.mp hgm
    have hgGraph : g ∈ G.edgeSet := G.mem_edgeFinset.mp (M.property.1 hgm'.1)
    let f := D.edgeCopy.symm ⟨g, hgGraph⟩
    have hf : D.edgeCopy f = ⟨g, hgGraph⟩ := Equiv.apply_symm_apply _ _
    obtain ⟨e₀, hf₀, hv₀⟩ := (D.piece_inc i ⟨v, hv⟩ f).mp (by
      rw [hf]
      exact hgm'.2)
    have hcopyEq₀ : D.copy i e₀ = g := by
      change (D.edgeCopy ⟨i, e₀⟩).val = g
      rw [← hf₀]
      exact congrArg Subtype.val hf
    have he₀M : D.copy i e₀ ∈ M.val := by
      rw [hcopyEq₀]
      exact hgm'.1
    have he₀ : e₀ ∈ D.restrictSubtypes M i :=
      (mem_restrictSubtypes D M i e₀).mpr he₀M
    rw [Finset.card_eq_one]
    refine ⟨e₀, ?_⟩
    ext e
    simp only [Finset.mem_filter, Finset.mem_singleton]
    constructor
    · rintro ⟨heM, hve⟩
      have hGinc : Sum.inr ⟨i, ⟨v, hv⟩⟩ ∈ (D.copy i e) :=
        (D.piece_inc i ⟨v, hv⟩ ⟨i, e⟩).2 ⟨e, rfl, hve⟩
      have hUnique : D.copy i e = g := by
        have hGmem : (D.copy i e) ∈ M.val :=
          (mem_restrictSubtypes D M i e).mp heM
        have hIn : D.copy i e ∈
            M.val.filter (fun q => Sum.inr ⟨i, ⟨v, hv⟩⟩ ∈ q) :=
          Finset.mem_filter.mpr ⟨hGmem, hGinc⟩
        rw [hg] at hIn
        exact Finset.mem_singleton.mp hIn
      have hsubtypeEq : (⟨i, e⟩ : Σ j, (B j).edgeSet) = ⟨i, e₀⟩ := by
        apply D.edgeCopy.injective
        exact Subtype.ext (by
          change D.copy i e = D.copy i e₀
          rw [hUnique, hcopyEq₀])
      cases hsubtypeEq
      rfl
    · intro he
      subst e
      exact ⟨he₀, hv₀⟩

/-- Restricting a perfect matching gives a perfect matching of each original
block whenever exactly one of its three joining edges is selected. -/
noncomputable def restrictOfOnePort (D : PrismSubstitution B d G)
    (M : Cubic.Matching.PerfectMatchingEdges G) (i : I)
    (hport : ((Finset.univ : Finset (Fin 3)).filter
      fun c => D.copy i (D.portEdge i c) ∈ M.val).card = 1) :
    Cubic.Matching.PerfectMatchingEdges (B i) := by
  classical
  let R := D.restrictEdges M i
  refine ⟨R, ?_, ?_⟩
  · intro e he
    obtain ⟨e', he', rfl⟩ := Finset.mem_image.mp he
    exact (B i).mem_edgeFinset.mpr e'.property
  · intro v
    have hcardSub := restricted_incident_card D M i hport v
    have hcardImage :
        (R.filter fun e => v ∈ e).card =
          ((D.restrictSubtypes M i).filter fun e => v ∈ e.val).card := by
      have hset : R.filter (fun e => v ∈ e) =
          ((D.restrictSubtypes M i).filter (fun e => v ∈ e.val)).image Subtype.val := by
        ext e
        simp [R, restrictEdges]
      rw [hset, Finset.card_image_iff.mpr (fun a _ b _ hab => Subtype.val_injective hab)]
    rw [hcardImage, hcardSub]

/-- Restrict a perfect matching of the substituted graph to each block. -/
noncomputable def restrict (D : PrismSubstitution B d G)
    (hB : ∀ i, (B i).IsCubic) (M : Cubic.Matching.PerfectMatchingEdges G) (i : I) :
    Cubic.Matching.PerfectMatchingEdges (B i) :=
  D.restrictOfOnePort M i (D.selectedPort_card_one hB M i)

theorem mem_restrict (D : PrismSubstitution B d G)
    (hB : ∀ i, (B i).IsCubic) (M : Cubic.Matching.PerfectMatchingEdges G) (i : I)
    (e : (B i).edgeSet) :
    e.val ∈ (D.restrict hB M i).val ↔ D.copy i e ∈ M.val := by
  exact mem_restrictEdges D M i e

end PrismSubstitution

end SnarkBounds
