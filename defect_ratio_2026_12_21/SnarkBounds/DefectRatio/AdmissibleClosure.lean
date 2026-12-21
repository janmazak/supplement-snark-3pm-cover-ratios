module

public import SnarkBounds.SmallCuts
public import SnarkBounds.AdmissibleFourPoleClosure
public import SnarkBounds.CC4PaperAdmissibility

@[expose] public section

/-!
# Admissible 4-pole closure (`lem:closure`)

Formalizes `lem:closure` of `defect_ratio.tex` using the exact
paper definition of an admissible 4-pole (`PaperAdmissibleFourPole`: connected,
bridgeless, four distinct pairwise nonadjacent end-vertices, girth at least 5,
two edge-disjoint connector paths using both dangling edges at each connector,
and boundary size at least 4 for every set of at least 2 vertices).

Reuses `SnarkBounds.smallCut_cyclicallyAtLeast` (`lem:composition-cuts`) for cyclic
4-edge-connectivity and the existing `FourPoleClosure` / `FourPoleClosureGirth`
lemmas for cubicity and girth at least 5.
-/

namespace SnarkBounds.DefectRatio

open SimpleGraph Finset

/-- Paper definition of an admissible 4-pole (`defect_ratio.tex`, Section 7):
well-formed with cubic completion, connected, bridgeless, pairwise nonadjacent
terminals, girth at least 5, two edge-disjoint connector paths, and the paper
boundary bound `|partial S| >= 4` for `|S| >= 2`. -/
structure PaperAdmissibleFourPole (Q : FourPole) : Prop where
  wellFormed : Q.IsWellFormed
  cubicCompletion : Q.IsCubicCompletion
  connected : Q.graph.Connected
  hasNoBridge : SimpleGraph.HasNoBridge Q.graph
  nonadjTerminals : ∀ x ∈ Q.terminals, ∀ y ∈ Q.terminals, x ≠ y → ¬ Q.graph.Adj x y
  girthGeFive : 5 ≤ Q.graph.girth
  twoConnectorPaths : Q.HasTwoConnectorPaths
  paperBoundaryBound : Q.HasPaperBoundaryBound

/-- Both CC4 poles `Q` and `N_4` satisfy `PaperAdmissibleFourPole`, discharging
from the already proved `CC4PaperAdmissibility.q_lemma15` and `n_lemma15`. -/
theorem q_paperAdmissible : PaperAdmissibleFourPole cc4SevenQPole :=
  let h := CC4PaperAdmissibility.q_lemma15
  { wellFormed := h.1.1.1
    cubicCompletion := h.1.1.2.1
    connected := h.1.1.2.2.1
    hasNoBridge := h.1.1.2.2.2.2.1
    nonadjTerminals := h.1.2
    girthGeFive := h.1.1.2.2.2.1
    twoConnectorPaths := h.2.2
    paperBoundaryBound := h.2.1 }

theorem n_paperAdmissible : PaperAdmissibleFourPole cc4NPole :=
  let h := CC4PaperAdmissibility.n_lemma15
  { wellFormed := h.1.1.1
    cubicCompletion := h.1.1.2.1
    connected := h.1.1.2.2.1
    hasNoBridge := h.1.1.2.2.2.2.1
    nonadjTerminals := h.1.2
    girthGeFive := h.1.1.2.2.2.1
    twoConnectorPaths := h.2.2
    paperBoundaryBound := h.2.1 }

private lemma finNext_succ_eq {n : Nat} (i : Fin (n + 1)) :
    finNext (n + 1) i = i + 1 := by
  apply Fin.ext
  simp [finNext, Fin.val_add]

private def circularSmallCutComp {Letter : Type*} (Q : Letter → FourPole)
    {n : Nat} (hn : 1 ≤ n) (W : Fin (n + 1) → Letter)
    (hwell : ∀ i, (Q (W i)).IsWellFormed) :
    SmallCutComposition (fourPoleCircularGraph Q W) n 2 where
  blockOf v := v.1
  left i j := ⟨i, (Q (W i)).left j⟩
  right i j := ⟨i, (Q (W i)).right j⟩
  left_block _ _ := rfl
  right_block _ _ := rfl
  junction_adj i j := by
    change (SimpleGraph.fromRel (fourPoleCircularRel Q W)).Adj
      ⟨i, (Q (W i)).right j⟩ ⟨i + 1, (Q (W (i + 1))).left j⟩
    rw [SimpleGraph.fromRel_adj]
    refine ⟨?_, Or.inl (Or.inr ⟨i, j, Or.inl ⟨rfl, ?_⟩⟩)⟩
    · intro heq
      have hi : i = i + 1 := congrArg (fun z : FourPoleWordVertex Q W => z.1) heq
      have hne : finNext (n + 1) i ≠ i := finNext_ne_self_of_two_le (by omega) i
      rw [finNext_succ_eq] at hne
      exact hne hi.symm
    · rw [finNext_succ_eq]
  junction_injective := by
    rintro ⟨i₁, j₁⟩ ⟨i₂, j₂⟩ heq
    rcases Sym2.eq_iff.mp heq with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · have ⟨hi, hterm⟩ := PSigma.ext_iff.mp h1
      dsimp at hi hterm
      subst hi
      have hreq : (Q (W i₁)).right j₁ = (Q (W i₁)).right j₂ := eq_of_heq hterm
      have hj : j₁ = j₂ := (hwell i₁).2.1 hreq
      subst hj
      rfl
    · have ⟨hi, hterm⟩ := PSigma.ext_iff.mp h1
      dsimp at hi hterm
      subst hi
      have hrl : (Q (W (i₂ + 1))).right j₁ = (Q (W (i₂ + 1))).left j₂ := eq_of_heq hterm
      exact False.elim ((hwell (i₂ + 1)).2.2.1 j₂ j₁ hrl.symm)
  link_same_block {u v} hadj hnot := by
    rcases fourPole_edge_cases Q W (by omega) hadj with hjunc | hsame
    · simp only [fourPoleJunctionEdges, Finset.mem_biUnion, Finset.mem_univ, true_and,
        fourPoleJunction, Finset.mem_image] at hjunc
      obtain ⟨i, j, he⟩ := hjunc
      rw [finNext_succ_eq] at he
      exact False.elim (hnot i j he.symm)
    · exact hsame

private lemma circularSmallCut_junctionEdge_eq {Letter : Type*} (Q : Letter → FourPole)
    {n : Nat} (hn : 1 ≤ n) (W : Fin (n + 1) → Letter)
    (hwell : ∀ i, (Q (W i)).IsWellFormed) (i : Fin (n + 1)) (j : Fin 2) :
    (circularSmallCutComp Q hn W hwell).junctionEdge (i, j) =
      s(⟨i, (Q (W i)).right j⟩, ⟨i + 1, (Q (W (i + 1))).left j⟩) := rfl

private def blockIso {Letter : Type*} (Q : Letter → FourPole)
    {n : Nat} (hn : 1 ≤ n) (W : Fin (n + 1) → Letter)
    (hwell : ∀ i, (Q (W i)).IsWellFormed) (i : Fin (n + 1)) :
    (Q (W i)).graph ≃g (circularSmallCutComp Q hn W hwell).blockGraph i where
  toFun u := ⟨⟨i, u⟩, rfl⟩
  invFun v := v.2 ▸ v.1.2
  left_inv _ := rfl
  right_inv v := by
    rcases v with ⟨⟨j, w⟩, hj⟩
    change j = i at hj
    subst j
    rfl
  map_rel_iff' {u v} := by
    dsimp [SmallCutComposition.blockGraph]
    rw [SimpleGraph.induce_adj, SimpleGraph.deleteEdges_adj]
    constructor
    · rintro ⟨hadj, _⟩
      exact fourPoleCircularGraph_adj_local_proved Q W (by omega) hadj
    · intro huv
      refine ⟨?_, ?_⟩
      · simpa [fourPoleFiberCast] using fourPoleFiberCast_adj Q W (i := i) rfl huv
      · rintro ⟨⟨k, j⟩, heq⟩
        rw [circularSmallCut_junctionEdge_eq] at heq
        rcases Sym2.eq_iff.mp heq with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · have hk1 : k = i := congrArg (fun z : FourPoleWordVertex Q W => z.1) h1
          have hk2 : k + 1 = i := congrArg (fun z : FourPoleWordVertex Q W => z.1) h2
          have hne : finNext (n + 1) i ≠ i := finNext_ne_self_of_two_le (by omega) i
          rw [finNext_succ_eq] at hne
          exact hne (hk1 ▸ hk2)
        · have hk1 : k = i := congrArg (fun z : FourPoleWordVertex Q W => z.1) h1
          have hk2 : k + 1 = i := congrArg (fun z : FourPoleWordVertex Q W => z.1) h2
          have hne : finNext (n + 1) i ≠ i := finNext_ne_self_of_two_le (by omega) i
          rw [finNext_succ_eq] at hne
          exact hne (hk1 ▸ hk2)

private lemma isBridgeless_of_iso {V₁ V₂ : Type*} {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂}
    (e : G₁ ≃g G₂) (hB : G₁.IsBridgeless) : G₂.IsBridgeless := by
  intro ed hed hb
  induction ed using Sym2.ind with
  | h x y =>
    have hadj : G₂.Adj x y := hed
    have hed1 : G₁.Adj (e.symm x) (e.symm y) := (e.symm.map_rel_iff).mpr hadj
    have hnb := hB s(e.symm x, e.symm y) hed1
    rw [SimpleGraph.isBridge_iff, not_not] at hnb
    rw [SimpleGraph.isBridge_iff] at hb
    apply hb
    obtain ⟨w⟩ := hnb
    let f : G₁.deleteEdges {s(e.symm x, e.symm y)} →g G₂.deleteEdges {s(x, y)} :=
      { toFun := e
        map_rel' := by
          intro a b hab
          rw [SimpleGraph.deleteEdges_adj] at hab ⊢
          refine ⟨e.map_rel_iff.mpr hab.1, fun hmem => hab.2 ?_⟩
          rw [Set.mem_singleton_iff] at hmem ⊢
          rcases Sym2.eq_iff.mp hmem with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · simp [← h1, ← h2]
          · simp [← h1, ← h2, Sym2.eq_swap] }
    exact ⟨by simpa [f] using w.map f⟩

private def blockHom {Letter : Type*} (Q : Letter → FourPole)
    {n : Nat} (W : Fin (n + 1) → Letter) (i : Fin (n + 1)) :
    (Q (W i)).graph →g fourPoleCircularGraph Q W where
  toFun x := ⟨i, x⟩
  map_rel' {a b} hab := by
    simpa [fourPoleFiberCast] using fourPoleFiberCast_adj Q W (i := i) rfl hab

private lemma blockHom_injective {Letter : Type*} (Q : Letter → FourPole)
    {n : Nat} (W : Fin (n + 1) → Letter) (i : Fin (n + 1)) :
    Function.Injective (blockHom Q W i) := fun a b h => by
  injection h

private lemma blockHom_edges_in_links {Letter : Type*} (Q : Letter → FourPole)
    {n : Nat} (hn : 1 ≤ n) (W : Fin (n + 1) → Letter)
    (hwell : ∀ i, (Q (W i)).IsWellFormed) (i : Fin (n + 1))
    {u v : (Q (W i)).Vertex} (p : (Q (W i)).graph.Walk u v)
    (e : Sym2 (FourPoleWordVertex Q W)) (he : e ∈ (p.map (blockHom Q W i)).edges) :
    e ∈ (circularSmallCutComp Q hn W hwell).links i := by
  rw [Walk.edges_map] at he
  obtain ⟨e₀, he₀, rfl⟩ := List.mem_map.mp he
  induction e₀ using Sym2.ind with
  | h a b =>
    have hadj0 : (Q (W i)).graph.Adj a b := p.adj_of_mem_edges he₀
    have hadj : (fourPoleCircularGraph Q W).Adj ⟨i, a⟩ ⟨i, b⟩ := (blockHom Q W i).map_rel hadj0
    rw [Sym2.map_mk, SmallCutComposition.mem_links_mk]
    refine ⟨hadj, ?_, rfl, rfl⟩
    rintro ⟨⟨k, l⟩, hjk⟩
    rw [circularSmallCut_junctionEdge_eq] at hjk
    rcases Sym2.eq_iff.mp hjk with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · have hk1 : k = i := congrArg (fun z : FourPoleWordVertex Q W => z.1) h1
      have hk2 : k + 1 = i := congrArg (fun z : FourPoleWordVertex Q W => z.1) h2
      have hne : finNext (n + 1) i ≠ i := finNext_ne_self_of_two_le (by omega) i
      rw [finNext_succ_eq] at hne
      exact hne (hk1 ▸ hk2)
    · have hk1 : k = i := congrArg (fun z : FourPoleWordVertex Q W => z.1) h1
      have hk2 : k + 1 = i := congrArg (fun z : FourPoleWordVertex Q W => z.1) h2
      have hne : finNext (n + 1) i ≠ i := finNext_ne_self_of_two_le (by omega) i
      rw [finNext_succ_eq] at hne
      exact hne (hk1 ▸ hk2)

private lemma blockHom_edges_disjoint {Letter : Type*} (Q : Letter → FourPole)
    {n : Nat} (W : Fin (n + 1) → Letter) (i : Fin (n + 1))
    {u₁ v₁ u₂ v₂ : (Q (W i)).Vertex}
    (p₁ : (Q (W i)).graph.Walk u₁ v₁) (p₂ : (Q (W i)).graph.Walk u₂ v₂)
    (hdisj : Disjoint p₁.edges.toFinset p₂.edges.toFinset) :
    Disjoint (p₁.map (blockHom Q W i)).edges.toFinset
      (p₂.map (blockHom Q W i)).edges.toFinset := by
  classical
  refine Finset.disjoint_left.mpr ?_
  intro e he1 he2
  simp only [Walk.edges_map, List.mem_toFinset, List.mem_map] at he1 he2
  obtain ⟨e1, he1m, rfl⟩ := he1
  obtain ⟨e2, he2m, heq⟩ := he2
  have h12 := sym2_map_injective_of_injective (blockHom_injective Q W i) heq
  subst h12
  exact Finset.disjoint_left.mp hdisj (List.mem_toFinset.mpr he1m) (List.mem_toFinset.mpr he2m)

private lemma fin2_cases (x : Fin 2) : x = 0 ∨ x = 1 := by
  fin_cases x <;> simp

private noncomputable def circularConnectorPaths {Letter : Type*} (Q : Letter → FourPole)
    {n : Nat} (hn : 1 ≤ n) (W : Fin (n + 1) → Letter)
    (hwell : ∀ i, (Q (W i)).IsWellFormed)
    (hpaths : ∀ i, (Q (W i)).HasTwoConnectorPaths) :
    SmallCutConnectorPaths (circularSmallCutComp Q hn W hwell) := by
  classical
  let D := circularSmallCutComp Q hn W hwell
  choose iL jL kR lR hij hkl p q hp hq hdisj using hpaths
  let perm : Fin (n + 1) → Equiv.Perm (Fin 2) := fun m =>
    if iL m = 0 then
      if kR m = 0 then Equiv.refl (Fin 2) else Equiv.swap 0 1
    else
      if lR m = 0 then Equiv.refl (Fin 2) else Equiv.swap 0 1
  have hperm_spec (m : Fin (n + 1)) :
      (iL m = 0 → perm m 0 = kR m ∧ perm m 1 = lR m) ∧
      (iL m = 1 → perm m 0 = lR m ∧ perm m 1 = kR m) := by
    have hk : (kR m = 0 ∧ lR m = 1) ∨ (kR m = 1 ∧ lR m = 0) := by
      have := hkl m
      rcases fin2_cases (kR m) with h1 | h1 <;> rcases fin2_cases (lR m) with h2 | h2 <;> simp_all
    rcases hk with ⟨hk0, hl1⟩ | ⟨hk1, hl0⟩
    · rcases fin2_cases (iL m) with hi | hi <;> simp [perm, hi, hk0, hl1]
    · rcases fin2_cases (iL m) with hi | hi <;> simp [perm, hi, hk1, hl0]
  have hwalk (m : Fin (n + 1)) (a : Fin 2) :
      D.left m a = blockHom Q W m (if a = iL m then (Q (W m)).left (iL m) else (Q (W m)).left (jL m)) ∧
      D.right m (perm m a) = blockHom Q W m (if a = iL m then (Q (W m)).right (kR m) else (Q (W m)).right (lR m)) := by
    have hi : (iL m = 0 ∧ jL m = 1) ∨ (iL m = 1 ∧ jL m = 0) := by
      have := hij m
      rcases fin2_cases (iL m) with h1 | h1 <;> rcases fin2_cases (jL m) with h2 | h2 <;> simp_all
    rcases hi with ⟨hi0, hj1⟩ | ⟨hi1, hj0⟩
    · obtain ⟨h0, h1⟩ := (hperm_spec m).1 hi0
      fin_cases a
      · exact ⟨by simp [D, circularSmallCutComp, blockHom, hi0]; rfl,
          by simp [D, circularSmallCutComp, blockHom, hi0, h0]; rfl⟩
      · exact ⟨by simp [D, circularSmallCutComp, blockHom, hi0, hj1]; rfl,
          by simp [D, circularSmallCutComp, blockHom, hi0, h1]; rfl⟩
    · obtain ⟨h0, h1⟩ := (hperm_spec m).2 hi1
      fin_cases a
      · exact ⟨by simp [D, circularSmallCutComp, blockHom, hi1, hj0]; rfl,
          by simp [D, circularSmallCutComp, blockHom, hi1, h0]; rfl⟩
      · exact ⟨by simp [D, circularSmallCutComp, blockHom, hi1]; rfl,
          by simp [D, circularSmallCutComp, blockHom, hi1, h1]; rfl⟩
  refine
    { rightIndex := perm
      path := fun m a =>
        if ha : a = iL m then
          ⟨((p m).map (blockHom Q W m)).copy
            (by have hw := (hwalk m a).1; split_ifs at hw; exact hw.symm)
            (by have hw := (hwalk m a).2; split_ifs at hw; exact hw.symm), by
            simpa [Walk.isPath_copy] using (hp m).map (blockHom_injective Q W m)⟩
        else
          ⟨((q m).map (blockHom Q W m)).copy
            (by have hw := (hwalk m a).1; split_ifs at hw; exact hw.symm)
            (by have hw := (hwalk m a).2; split_ifs at hw; exact hw.symm), by
            simpa [Walk.isPath_copy] using (hq m).map (blockHom_injective Q W m)⟩
      edge_in_links := fun m a e he => by
        by_cases ha : a = iL m
        · simp only [dite_eq_left ha, Walk.edges_copy] at he
          exact blockHom_edges_in_links Q hn W hwell m (p m) e he
        · simp only [dite_eq_right ha, Walk.edges_copy] at he
          exact blockHom_edges_in_links Q hn W hwell m (q m) e he
      disjoint := fun m a b hab => by
        have hi : (iL m = 0 ∧ jL m = 1) ∨ (iL m = 1 ∧ jL m = 0) := by
          have := hij m
          rcases fin2_cases (iL m) with h1 | h1 <;> rcases fin2_cases (jL m) with h2 | h2 <;> simp_all
        by_cases ha : a = iL m
        · have hb : b ≠ iL m := by intro h; exact hab (ha.trans h.symm)
          simp only [dite_eq_left ha, dite_eq_right hb, Walk.edges_copy]
          exact blockHom_edges_disjoint Q W m (p m) (q m) (hdisj m)
        · have hb : b = iL m := by
            rcases hi with ⟨hi0, _⟩ | ⟨hi1, _⟩ <;> fin_cases a <;> fin_cases b <;> simp_all
          simp only [dite_eq_right ha, dite_eq_left hb, Walk.edges_copy]
          exact (blockHom_edges_disjoint Q W m (p m) (q m) (hdisj m)).symm }

private lemma paperBoundary_le_ambient {Letter : Type*} (Q : Letter → FourPole)
    {n : Nat} (hn : 1 ≤ n) (W : Fin (n + 1) → Letter)
    (hwell : ∀ i, (Q (W i)).IsWellFormed)
    (S : Finset (FourPoleWordVertex Q W)) (i0 : Fin (n + 1))
    (h_single : ∀ v ∈ S, v.1 = i0) :
    fourPolePaperBoundary (Q (W i0)) (fourPoleLocalShore Q W S i0) ≤
      (SimpleGraph.edgeBoundary (fourPoleCircularGraph Q W) S).card := by
  let Q0 := Q (W i0)
  let X0 := fourPoleLocalShore Q W S i0
  have hsingle' : ∀ j, j ≠ i0 → ∀ v, (⟨j, v⟩ : FourPoleWordVertex Q W) ∉ S := by
    intro j hj v hv
    exact hj (h_single ⟨j, v⟩ hv)
  have h_empty_next : ∀ v, (⟨finNext (n + 1) i0, v⟩ : FourPoleWordVertex Q W) ∉ S :=
    hsingle' _ (finNext_ne_self_of_two_le (by omega) i0)
  have h_empty_prev : ∀ v, (⟨fourPoleClosure_finPrev (n + 1) i0, v⟩ : FourPoleWordVertex Q W) ∉ S :=
    hsingle' _ (fourPoleClosure_finPrev_ne_self (by omega) i0)
  have hsub_int := fourPoleInternalBoundary_subset Q W S i0
  have hsub_R := fourPoleRightJunctionBoundary_subset Q W (by omega) S i0 h_empty_next
  have hsub_L := fourPoleLeftJunctionBoundary_subset Q W (by omega) S i0 h_empty_prev
  have hdisj_RL : Disjoint (fourPoleJunction Q W i0)
      (fourPoleJunction Q W (fourPoleClosure_finPrev (n + 1) i0)) :=
    fourPoleJunction_disjoint Q W hwell i0 (fourPoleClosure_finPrev (n + 1) i0)
      (fourPoleClosure_finPrev_ne_self (by omega) i0).symm
  have hdisj_int_R : Disjoint (fourPoleInternalEdges Q W i0) (fourPoleJunction Q W i0) :=
    fourPoleInternal_junction_disjoint Q W (by omega) i0 i0
  have hdisj_int_L : Disjoint (fourPoleInternalEdges Q W i0)
      (fourPoleJunction Q W (fourPoleClosure_finPrev (n + 1) i0)) :=
    fourPoleInternal_junction_disjoint Q W (by omega) i0 (fourPoleClosure_finPrev (n + 1) i0)
  have hcard_int : ((SimpleGraph.edgeBoundary Q0.graph X0).image
      (fun e => Sym2.map (fourPoleVertexEmbedding Q W i0) e)).card =
      (SimpleGraph.edgeBoundary Q0.graph X0).card :=
    Finset.card_image_of_injective _
      (sym2_map_injective_of_injective (fourPoleVertexEmbedding Q W i0).injective)
  have hcard_R := fourPoleRightJunctionBoundary_card Q W (by omega) i0 (hwell i0) S
  have hcard_L := fourPoleLeftJunctionBoundary_card Q W (by omega) i0 (hwell i0) S
  have hdisj1 : Disjoint ((SimpleGraph.edgeBoundary Q0.graph X0).image
      (fun e => Sym2.map (fourPoleVertexEmbedding Q W i0) e))
      (fourPoleRightJunctionBoundary Q W S i0) :=
    Disjoint.mono (hsub_int.trans Finset.inter_subset_right)
      (hsub_R.trans Finset.inter_subset_right) hdisj_int_R
  have hdisj2 : Disjoint ((SimpleGraph.edgeBoundary Q0.graph X0).image
      (fun e => Sym2.map (fourPoleVertexEmbedding Q W i0) e))
      (fourPoleLeftJunctionBoundary Q W S i0) :=
    Disjoint.mono (hsub_int.trans Finset.inter_subset_right)
      (hsub_L.trans Finset.inter_subset_right) hdisj_int_L
  have hdisj3 : Disjoint (fourPoleRightJunctionBoundary Q W S i0)
      (fourPoleLeftJunctionBoundary Q W S i0) :=
    Disjoint.mono (hsub_R.trans Finset.inter_subset_right)
      (hsub_L.trans Finset.inter_subset_right) hdisj_RL
  have hunion : ((SimpleGraph.edgeBoundary Q0.graph X0).image
      (fun e => Sym2.map (fourPoleVertexEmbedding Q W i0) e)) ∪
      (fourPoleRightJunctionBoundary Q W S i0 ∪ fourPoleLeftJunctionBoundary Q W S i0) ⊆
      SimpleGraph.edgeBoundary (fourPoleCircularGraph Q W) S :=
    Finset.union_subset (hsub_int.trans Finset.inter_subset_left)
      (Finset.union_subset (hsub_R.trans Finset.inter_subset_left)
        (hsub_L.trans Finset.inter_subset_left))
  have hle := Finset.card_le_card hunion
  rw [Finset.card_union_of_disjoint (Finset.disjoint_union_right.mpr ⟨hdisj1, hdisj2⟩),
    Finset.card_union_of_disjoint hdisj3, hcard_int, hcard_R, hcard_L] at hle
  have hLR : (X0 ∩ Finset.univ.image Q0.right).card +
      (X0 ∩ Finset.univ.image Q0.left).card = (X0 ∩ Q0.terminals).card := by
    rw [add_comm, ← terminal_inter_card_eq_left_add_right Q0 (hwell i0) X0]
  dsimp only [Q0, X0] at hle hLR
  dsimp only [fourPolePaperBoundary, Q0, X0]
  omega

/-- `lem:closure` of `defect_ratio.tex`: a circular composition of at
least `2` admissible 4-poles is simple, cubic, has girth at least `5`, and is
cyclically `4`-edge-connected. -/
theorem fourPole_paperAdmissibleClosure
    {Letter : Type*} (Q : Letter → FourPole)
    {k : Nat} [NeZero k] (W : Fin k → Letter) (hk : 2 ≤ k)
    (hadm : ∀ i, PaperAdmissibleFourPole (Q (W i))) :
    Std.Irrefl (fourPoleCircularGraph Q W).Adj ∧
      IsCubic (fourPoleCircularGraph Q W) ∧
      5 ≤ (fourPoleCircularGraph Q W).girth ∧
      SimpleGraph.CyclicallyAtLeast (fourPoleCircularGraph Q W) 4 := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
  have hn : 1 ≤ n := by omega
  have hwell : ∀ i, (Q (W i)).IsWellFormed := fun i => (hadm i).wellFormed
  have hcubic : IsCubic (fourPoleCircularGraph Q W) :=
    fourPoleCircularGraph_cubic Q W hk hwell (fun i => (hadm i).cubicCompletion)
  have htwo : FourPoleTwoJunctionCycleCondition Q W :=
    twoJunctionCycleCondition_of_nonadj Q W hk hwell (fun i => (hadm i).nonadjTerminals)
  have hgirth : 5 ≤ (fourPoleCircularGraph Q W).girth := by
    let : Nonempty (FourPoleWordVertex Q W) := ⟨⟨0, (Q (W 0)).left 0⟩⟩
    apply girth_lower_of_cycle_lengths 5
    · apply SimpleGraph.not_isAcyclic_of_two_le_degree
      intro z
      rw [← incident_card_eq_degree, hcubic z]
      omega
    · intro z p hp
      exact cycle_length_lower_of_visitedBlocks (fun w : FourPoleWordVertex Q W => w.1) p 5
        (fourPoleCircularCycle_length_local_of_girth Q W hk
          (fun i => (hadm i).girthGeFive) z p hp)
        (fourPoleCircularCycle_length_junction_of_wellFormed Q W hk hwell htwo z p hp)
  have hcc4 : SimpleGraph.CyclicallyAtLeast (fourPoleCircularGraph Q W) 4 := by
    let D := circularSmallCutComp Q hn W hwell
    let P := circularConnectorPaths Q hn W hwell (fun i => (hadm i).twoConnectorPaths)
    apply smallCut_cyclicallyAtLeast D P
    · intro i
      exact (blockIso Q hn W hwell i).connected_iff.mp (hadm i).connected
    · intro i
      apply isBridgeless_of_iso (blockIso Q hn W hwell i)
      intro e he
      exact (hadm i).hasNoBridge e (SimpleGraph.mem_edgeFinset.mpr he)
    · omega
    · decide
    · omega
    · intro start len hlen1 hlen2 S hS hcyc
      have hlen : len = 1 := by omega
      subst hlen
      rw [D.stripBoundary_eq start 1 S hS]
      have hsame : ∀ v ∈ S, v.1 = start := by
        intro v hv
        have hmem := (D.mem_stripVertices start 1 v).mp (hS hv)
        change (v.1 - start).val < 1 at hmem
        have hzero : (v.1 - start).val = 0 := by omega
        have hfin : v.1 - start = 0 := Fin.ext hzero
        exact sub_eq_zero.mp hfin
      have hcard3 : 3 ≤ S.card := by
        by_contra hlt
        exact not_cyclicShore_of_card_le_two (fourPoleCircularGraph Q W) S (by omega) hcyc
      have hX0_card : 2 ≤ (fourPoleLocalShore Q W S start).card := by
        have hinj : Function.Injective (fourPoleVertexEmbedding Q W start) :=
          (fourPoleVertexEmbedding Q W start).injective
        have him : S = (fourPoleLocalShore Q W S start).image
            (fourPoleVertexEmbedding Q W start) := by
          ext ⟨j, u⟩
          simp only [Finset.mem_image, fourPoleVertexEmbedding, Function.Embedding.coeFn_mk]
          constructor
          · intro hj
            have hjs : (⟨j, u⟩ : FourPoleWordVertex Q W).1 = start := hsame ⟨j, u⟩ hj
            dsimp at hjs
            subst j
            exact ⟨u, (mem_fourPoleLocalShore_iff Q W S start u).mpr hj, rfl⟩
          · rintro ⟨u', hu', heq⟩
            rcases PSigma.ext_iff.mp heq with ⟨hj, hu⟩
            dsimp at hj hu
            subst j
            have hu'eq : u' = u := eq_of_heq hu
            subst u'
            exact (mem_fourPoleLocalShore_iff Q W S start u).mp hu'
        rw [him, Finset.card_image_of_injective _ hinj] at hcard3
        omega
      exact ((hadm start).paperBoundaryBound _ hX0_card).trans
        (paperBoundary_le_ambient Q hn W hwell S start hsame)
  exact ⟨⟨fun v => (fourPoleCircularGraph Q W).loopless.irrefl v⟩, hcubic, hgirth, hcc4⟩

end SnarkBounds.DefectRatio
