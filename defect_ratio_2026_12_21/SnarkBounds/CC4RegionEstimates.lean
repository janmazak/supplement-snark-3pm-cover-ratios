module

public import SnarkBounds.CC4RegionTree
public import SnarkBounds.CC4RegionCounting
public import SnarkBounds.CC4PentagonBound

@[expose] public section

namespace SnarkBounds

open Finset SimpleGraph Cubic.Matching
open scoped Classical

variable {V : Type*} [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj] (F : PerfectMatchingEdges G)

/-- The three vertex and edge sets counted by n_e, n_5 and f. -/
noncomputable def cc4EvenVertices : Finset V :=
  let c := (twoFactorGraph (G.edgeFinset \ F.val)).connectedComponentMk
  univ.filter fun v => Even (c v).supp.ncard

noncomputable def cc4PentagonVertices : Finset V :=
  let c := (twoFactorGraph (G.edgeFinset \ F.val)).connectedComponentMk
  univ.filter fun v => (c v).supp.ncard = 5

noncomputable def cc4Internal : Finset (Sym2 V) :=
  F.val.filter fun e => ∀ X ∈ cc4FiveShores G F, e ∉ edgeBoundary G X

noncomputable def cc4RegionOf (u : V) : ↥(cc4Regions G F) :=
  ⟨_, mem_image_of_mem (fun w => univ.filter fun v =>
    ∀ X ∈ cc4FiveShores G F, (w ∈ X ↔ v ∈ X)) (mem_univ u)⟩

theorem cc4_mem_region (u : V) (R : ↥(cc4Regions G F)) :
    u ∈ R.val ↔ cc4RegionOf G F u = R := by
  constructor
  · intro hu
    apply Subtype.ext
    obtain ⟨w, _, hw⟩ := mem_image.mp R.property
    rw [← hw] at hu ⊢
    have h := (mem_filter.mp hu).2
    exact filter_congr fun v _ => ⟨fun hv X hx => (h X hx).trans (hv X hx),
      fun hv X hx => (h X hx).symm.trans (hv X hx)⟩
  · rintro rfl
    exact mem_filter.mpr ⟨mem_univ _, fun _ _ => Iff.rfl⟩

/-- An edge of F avoids every matching five-cut iff its endpoints lie in one region. -/
theorem cc4_internal_iff (e : Sym2 V) (he : e ∈ F.val) :
    e ∈ cc4Internal G F ↔ ∀ u ∈ e, ∀ v ∈ e, cc4RegionOf G F u = cc4RegionOf G F v := by
  constructor
  · intro hi u hu v hv
    have same (a b : V) (ha : a ∈ e) (hb : b ∈ e) (X) (hx : X ∈ cc4FiveShores G F)
        (haX : a ∈ X) : b ∈ X := by
      by_contra hbX
      have hab : a ≠ b := by rintro rfl; exact hbX haX
      apply (mem_filter.mp hi).2 X hx
      refine mem_filter.mpr ⟨F.property.1 he, a, haX, b, hbX, ?_⟩
      obtain ⟨x, y, rfl⟩ := sym2_exists e
      rcases Sym2.mem_iff.mp ha with rfl | rfl <;>
        rcases Sym2.mem_iff.mp hb with rfl | rfl <;>
        first | exact rfl | exact Sym2.eq_swap | exact (hab rfl).elim
    apply (cc4_mem_region G F u _).mp
    exact mem_filter.mpr ⟨mem_univ _, fun X hx =>
      ⟨same v u hv hu X hx, same u v hu hv X hx⟩⟩
  · intro h
    refine mem_filter.mpr ⟨he, fun X hx heX => ?_⟩
    obtain ⟨_, u, hu, v, hv, rfl⟩ := mem_filter.mp heX
    have hvu := (cc4_mem_region G F v _).mpr (h v (by simp) u (by simp))
    exact hv (((mem_filter.mp hvu).2 X hx).mp hu)

noncomputable def cc4LocalEdges (R : ↥(cc4Regions G F)) :=
  F.val ∩ internalEdges G R.val

private noncomputable def cc4PentagonComponents :=
  Finset.filter (fun C : (twoFactorGraph (G.edgeFinset \ F.val)).ConnectedComponent =>
    C.supp.ncard = 5) Finset.univ

private noncomputable def cc4ComponentEdges
    (C : (twoFactorGraph (G.edgeFinset \ F.val)).ConnectedComponent) :=
  internalEdges (twoFactorGraph (G.edgeFinset \ F.val)) C.supp.toFinset

private theorem cc4_component_edges_injective (hC : IsCubic G) :
    Set.InjOn (cc4ComponentEdges G F) (cc4PentagonComponents G F : Set _) := by
  intro C hC' D hD' he
  obtain ⟨v, hv⟩ := C.nonempty_supp
  have hpos : 0 < (twoFactorGraph (G.edgeFinset \ F.val)).degree v := by
    rw [cc4_factor_degree G hC]
    omega
  obtain ⟨w, hw⟩ :=
    (twoFactorGraph (G.edgeFinset \ F.val)).degree_pos_iff_exists_adj v |>.mp hpos
  have heC : s(v,w) ∈ cc4ComponentEdges G F C := by
    change s(v,w) ∈ internalEdges (twoFactorGraph (G.edgeFinset \ F.val)) C.supp.toFinset
    apply mem_filter.mpr
    refine ⟨mem_edgeFinset.mpr hw, ?_⟩
    intro a ha
    rcases Sym2.mem_iff.mp ha with hav | haw
    · subst a
      exact Set.mem_toFinset.mpr hv
    · subst a
      exact Set.mem_toFinset.mpr ((C.mem_supp_congr_adj hw).mp hv)
  have heD : s(v,w) ∈ cc4ComponentEdges G F D := he ▸ heC
  have hvD : v ∈ D.supp := by
    have h := (mem_filter.mp heD).2
    exact Set.mem_toFinset.mp (h v (Sym2.mem_mk_left _ _))
  have hvc : (twoFactorGraph (G.edgeFinset \ F.val)).connectedComponentMk v = C :=
    (ConnectedComponent.mem_supp_iff C v).mp hv
  have hvd : (twoFactorGraph (G.edgeFinset \ F.val)).connectedComponentMk v = D :=
    (ConnectedComponent.mem_supp_iff D v).mp hvD
  exact hvc.symm.trans hvd

theorem cc4_pentagon_vertices_card (hC : IsCubic G) :
    (cc4PentagonVertices G F).card = 5 * (cc4Pentagons G F).card := by
  let H := twoFactorGraph (G.edgeFinset \ F.val)
  let P := cc4PentagonComponents G F
  let f := fun v : V => H.connectedComponentMk v
  have hmap : ((cc4PentagonVertices G F : Finset V) : Set V).MapsTo f (P : Set _) := by
    intro v hv
    change f v ∈ P
    exact mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hv).2⟩
  have hvertices := Finset.card_eq_sum_card_fiberwise hmap
  have hfiber (C : H.ConnectedComponent) (hCmem : C ∈ P) :
      ((cc4PentagonVertices G F).filter fun v => f v = C).card = 5 := by
    have hset : (cc4PentagonVertices G F).filter (fun v => f v = C) =
        C.supp.toFinset := by
      ext v
      simp only [mem_filter, Set.mem_toFinset, f]
      constructor
      · rintro ⟨hv, rfl⟩
        exact (ConnectedComponent.mem_supp_iff _ _).mpr rfl
      · intro hv
        have hvc : H.connectedComponentMk v = C :=
          (ConnectedComponent.mem_supp_iff C v).mp hv
        refine ⟨mem_filter.mpr ⟨mem_univ _, ?_⟩, hvc⟩
        rw [hvc]
        exact (mem_filter.mp hCmem).2
    rw [hset]
    change C.supp.toFinset.card = 5
    have hcount : C.supp.ncard = C.supp.toFinset.card := by
      simpa using Set.ncard_eq_toFinset_card C.supp
    exact hcount.symm.trans (mem_filter.mp hCmem).2
  rw [← show P.image (cc4ComponentEdges G F) = cc4Pentagons G F by rfl]
  rw [card_image_of_injOn (cc4_component_edges_injective G F hC), hvertices]
  have hsum : (∑ C ∈ P, ((cc4PentagonVertices G F).filter fun v => f v = C).card) =
      ∑ C ∈ P, 5 := by
    apply sum_congr rfl
    intro C hCp
    exact hfiber C hCp
  rw [hsum]
  simp [mul_comm]
  rfl

private theorem sum_vertices (A : Finset V) :
    ∑ R : ↥(cc4Regions G F), ((A ∩ R.val).card : ℤ) = A.card := by
  have he := card_eq_sum_card_fiberwise (s := A) (t := univ)
    (f := cc4RegionOf G F) (fun _ _ => mem_univ _)
  have heq (R : ↥(cc4Regions G F)) :
      A.filter (fun v => cc4RegionOf G F v = R) = A ∩ R.val := by
    ext v
    simp [cc4_mem_region]
  simp_rw [heq] at he
  exact_mod_cast he.symm

private theorem sum_internal :
    ∑ R : ↥(cc4Regions G F), ((cc4LocalEdges G F R).card : ℤ) =
      (cc4Internal G F).card := by
  let f := fun e : Sym2 V => cc4RegionOf G F e.out.1
  have he := card_eq_sum_card_fiberwise (s := cc4Internal G F) (t := univ)
    (f := f) (fun _ _ => mem_univ _)
  have heq (R : ↥(cc4Regions G F)) :
      (cc4Internal G F).filter (fun e => f e = R) = cc4LocalEdges G F R := by
    ext e
    constructor
    · intro h
      obtain ⟨hi, hr⟩ := mem_filter.mp h
      have hf := (mem_filter.mp hi).1
      refine mem_inter.mpr ⟨hf, mem_filter.mpr ⟨F.property.1 hf, fun u hu => ?_⟩⟩
      exact (cc4_mem_region G F u R).mpr
        (((cc4_internal_iff G F e hf).mp hi u hu _ e.out_fst_mem).trans hr)
    · intro h
      obtain ⟨hf, hg⟩ := mem_inter.mp h
      have inside (u) (hu : u ∈ e) := (cc4_mem_region G F u R).mp ((mem_filter.mp hg).2 u hu)
      exact mem_filter.mpr ⟨(cc4_internal_iff G F e hf).mpr
        (fun u hu v hv => (inside u hu).trans (inside v hv).symm), inside _ e.out_fst_mem⟩
  simp_rw [heq] at he
  exact_mod_cast he.symm

/-- Edges counted twice at the node R in the sum of branch boundaries. -/
noncomputable def cc4Through (T : SimpleGraph ↥(cc4Regions G F)) (R : ↥(cc4Regions G F)) :=
  F.val.filter fun e => ∃ i j, T.Adj R i ∧ T.Adj R j ∧ i ≠ j ∧
    ∃ u ∈ e, ∃ v ∈ e, u ∈ cc4Branch T R i ∧ v ∈ cc4Branch T R j

/-- An odd union of complementary cycles has at least five vertices.
Its boundary is an odd cut in the matching, with at most one edge per vertex. -/
private theorem cc4_odd_union_size (hC : IsCubic G) (hc : CyclicallyAtLeast G 4)
    (X : Finset V) (ho : Odd X.card)
    (hclosed : ∀ u v, (twoFactorGraph (G.edgeFinset \ F.val)).connectedComponentMk u =
      (twoFactorGraph (G.edgeFinset \ F.val)).connectedComponentMk v → u ∈ X → v ∈ X) :
    5 ≤ X.card := by
  have hb : edgeBoundary G X ⊆ F.val := by
    intro e he
    obtain ⟨hg, u, hu, v, hv, rfl⟩ := mem_filter.mp he
    by_contra hf
    have ha : (twoFactorGraph (G.edgeFinset \ F.val)).Adj u v := by
      change s(u,v) ∈ (twoFactorGraph (G.edgeFinset \ F.val)).edgeSet
      rw [← mem_edgeFinset, cc4_factor_edges G F]
      exact mem_sdiff.mpr ⟨hg, hf⟩
    exact hv (hclosed u v (ConnectedComponent.sound ha.reachable) hu)
  have hsub : edgeBoundary G X ⊆ X.biUnion (fun v => F.val.filter (fun e => v ∈ e)) := by
    intro e he
    have hf := hb he
    obtain ⟨_, u, hu, v, _, rfl⟩ := mem_filter.mp he
    exact mem_biUnion.mpr ⟨u, hu, mem_filter.mpr ⟨hf, Sym2.mem_mk_left _ _⟩⟩
  refine (cc4_odd_matching_cut_ge_five G hC hc F X ho hb).trans
    ((card_le_card hsub).trans (card_biUnion_le.trans ?_))
  simp [F.property.2]

private theorem cc4_same_region_of_component (R : ↥(cc4Regions G F)) (a b : V)
    (hab : (twoFactorGraph (G.edgeFinset \ F.val)).connectedComponentMk a =
      (twoFactorGraph (G.edgeFinset \ F.val)).connectedComponentMk b)
    (ha : a ∈ R.val) : b ∈ R.val := by
  obtain ⟨w, _, hw⟩ := mem_image.mp R.property
  rw [← hw] at ha ⊢
  exact mem_filter.mpr ⟨mem_univ _, fun Y hy => ((mem_filter.mp ha).2 Y hy).trans
    (cc4_cut_side_constant_on_two_factor_components G F Y (mem_filter.mp hy).2.2 a b hab)⟩

/-- For a vertex in a region, both its cycle and the rest of the region
are unions of complementary cycles. Apply the odd-shore estimate to each. -/
private theorem cc4_region_component_sizes (hC : IsCubic G) (hc : CyclicallyAtLeast G 4)
    (R : ↥(cc4Regions G F)) (v : V) (hv : v ∈ R.val) :
    let k := ((twoFactorGraph (G.edgeFinset \ F.val)).connectedComponentMk v).supp.ncard
    k ≤ R.val.card ∧ (Odd k → 5 ≤ k) ∧ (Odd (R.val.card - k) → 5 ≤ R.val.card - k) := by
  let c := (twoFactorGraph (G.edgeFinset \ F.val)).connectedComponentMk
  let X := (c v).supp.toFinset
  have hx (w) : w ∈ X ↔ c w = c v := by
    rw [Set.mem_toFinset, ConnectedComponent.mem_supp_iff]
  have hr := cc4_same_region_of_component G F R
  have hsub : X ⊆ R.val := fun w hw => hr v w ((hx w).mp hw).symm hv
  have hcard : (c v).supp.ncard = X.card := by
    simpa [X] using Set.ncard_eq_toFinset_card (c v).supp
  dsimp only
  rw [hcard]
  refine ⟨card_le_card hsub, fun ho => cc4_odd_union_size G F hC hc X ho ?_, ?_⟩
  · exact fun a b hab ha => (hx b).mpr (hab.symm.trans ((hx a).mp ha))
  · rw [← card_sdiff_of_subset hsub]
    intro ho
    apply cc4_odd_union_size G F hC hc _ ho
    intro a b hab ha
    obtain ⟨har, han⟩ := mem_sdiff.mp ha
    exact mem_sdiff.mpr ⟨hr a b hab har, fun hb => han ((hx a).mpr (hab.trans ((hx b).mp hb)))⟩

theorem cc4_leaf_region (hC : IsCubic G) (hc : CyclicallyAtLeast G 4)
    (R : ↥(cc4Regions G F)) (hle : R.val.card ≤ 5) (ho : Odd R.val.card) :
    R.val.card = 5 ∧ (cc4PentagonVertices G F ∩ R.val).card = 5 := by
  have h (v) (hv : v ∈ R.val) : R.val.card = 5 ∧ v ∈ cc4PentagonVertices G F := by
    obtain ⟨h1, h2, h3⟩ := cc4_region_component_sizes G F hC hc R v hv
    let C := (twoFactorGraph (G.edgeFinset \ F.val)).connectedComponentMk v
    have hpos : 0 < C.supp.ncard := by
      rw [Set.ncard_eq_toFinset_card]
      obtain ⟨w, hw⟩ := C.nonempty_supp
      exact card_pos.mpr ⟨w, by simpa using hw⟩
    unfold C at hpos
    simp only [Nat.odd_iff] at ho h2 h3
    refine ⟨by omega, mem_filter.mpr ⟨mem_univ _, by omega⟩⟩
  obtain ⟨v, hv⟩ := card_pos.mp ho.pos
  have hs : R.val ⊆ cc4PentagonVertices G F := fun w hw => (h w hw).2
  rw [inter_eq_right.mpr hs]
  exact ⟨(h v hv).1, (h v hv).1⟩

theorem cc4_degree_two_region (hC : IsCubic G) (hc : CyclicallyAtLeast G 4)
    (R : ↥(cc4Regions G F)) (hle : R.val.card ≤ 10) (he : Even R.val.card) :
    R.val.card = (cc4PentagonVertices G F ∩ R.val).card + (cc4EvenVertices G F ∩ R.val).card := by
  have hu : (cc4PentagonVertices G F ∩ R.val) ∪ (cc4EvenVertices G F ∩ R.val) = R.val := by
    refine Subset.antisymm (union_subset inter_subset_right inter_subset_right) ?_
    intro v hv
    obtain ⟨h1, h2, h3⟩ := cc4_region_component_sizes G F hC hc R v hv
    simp only [cc4PentagonVertices, cc4EvenVertices, mem_union, mem_inter, mem_filter,
      mem_univ, hv, true_and, and_true, Nat.even_iff]
    simp only [Nat.odd_iff, Nat.even_iff] at h2 h3 he
    omega
  have hd : Disjoint (cc4PentagonVertices G F ∩ R.val) (cc4EvenVertices G F ∩ R.val) := by
    intro S h5 heven v hv
    have hp := (mem_filter.mp (mem_inter.mp (h5 hv)).1).2
    have he' := (mem_filter.mp (mem_inter.mp (heven hv)).1).2
    rw [Nat.even_iff, hp] at he'
    contradiction
  rw [← card_union_of_disjoint hd, hu]

/-- The set Q consists of the degree-two regions made up of even cycles. -/
noncomputable def cc4EvenTwoRegions (T : SimpleGraph ↥(cc4Regions G F)) :=
  univ.filter fun R => T.degree R = 2 ∧ R.val ⊆ cc4EvenVertices G F

/-- A pentagon meeting a region contributes all five of its vertices. -/
private theorem cc4_five_in_region (R : ↥(cc4Regions G F))
    (hp : 0 < (cc4PentagonVertices G F ∩ R.val).card) :
    5 ≤ (cc4PentagonVertices G F ∩ R.val).card := by
  obtain ⟨v, hv⟩ := card_pos.mp hp
  obtain ⟨hv5, hvR⟩ := mem_inter.mp hv
  let C := (twoFactorGraph (G.edgeFinset \ F.val)).connectedComponentMk v
  have hC : C.supp.ncard = 5 := (mem_filter.mp hv5).2
  have hcard : C.supp.toFinset.card = 5 := by
    simpa using (Set.ncard_eq_toFinset_card C.supp).symm.trans hC
  rw [← hcard]
  apply card_le_card
  intro w hw
  have hwC := (ConnectedComponent.mem_supp_iff C w).mp (Set.mem_toFinset.mp hw)
  refine mem_inter.mpr ⟨mem_filter.mpr ⟨mem_univ _, ?_⟩,
    cc4_same_region_of_component G F R v w hwC.symm hvR⟩
  exact congrArg (fun D => D.supp.ncard) hwC |>.trans hC

/-- The incidence identity for each region of the tree. -/
structure CC4RegionSteps : Prop where
  incidence : ∀ T : SimpleGraph ↥(cc4Regions G F), CC4Displays G F T →
    ∀ R, 5 * T.degree R + 2 * (cc4LocalEdges G F R).card =
      R.val.card + 2 * (cc4Through G F T R).card

private theorem cc4_display_degree_sum (T : SimpleGraph ↥(cc4Regions G F))
    (ht : CC4Displays G F T) :
    ∑ R, (T.degree R : ℤ) = 2 * ((Fintype.card ↥(cc4Regions G F) : ℤ) - 1) := by
  have h := ht.1.card_edgeFinset
  rw [← Nat.cast_sum, T.sum_degrees_eq_twice_card_edges]
  omega

/-- Count the nodes outside Q using the branch incidence identity. -/
theorem cc4_region_count_of_steps (hC : IsCubic G) (hc : CyclicallyAtLeast G 4)
    [Nontrivial ↥(cc4Regions G F)] (T : SimpleGraph ↥(cc4Regions G F))
    (ht : CC4Displays G F T) (localFacts : CC4RegionSteps G F) :
    Fintype.card ↥(cc4Regions G F) + 2 ≤ (cc4EvenTwoRegions G F T).card +
      2 * ((cc4Internal G F).card + (cc4Pentagons G F).card) := by
  have hp := sum_vertices G F (cc4PentagonVertices G F)
  rw [cc4_pentagon_vertices_card G F hC, Nat.cast_mul, Nat.cast_ofNat] at hp
  have h := cc4_count_region_nodes (cc4EvenTwoRegions G F T)
    (fun R => T.degree R) (fun R => (cc4LocalEdges G F R).card)
    (fun R => (cc4PentagonVertices G F ∩ R.val).card) _ _ (by
      intro R
      have hpos := ht.1.connected.preconnected.degree_pos_of_nontrivial R
      have hinc := localFacts.incidence T ht R
      refine ⟨by omega, by omega, by omega, fun hr => ?_, ?_⟩
      · have := (mem_filter.mp hr).2.1
        omega
      intro hout hd hi
      by_cases h1 : T.degree R = 1
      · have hl := cc4_leaf_region G F hC hc R (by omega) (by rw [Nat.odd_iff]; omega)
        omega
      have hd2 := cc4_degree_two_region G F hC hc R (by omega) (by rw [Nat.even_iff]; omega)
      have hlt : (cc4EvenVertices G F ∩ R.val).card < R.val.card := by
        apply card_lt_card
        refine ⟨inter_subset_right, fun hsub => hout ?_⟩
        exact mem_filter.mpr ⟨mem_univ _, by omega, Subset.trans hsub inter_subset_left⟩
      have := cc4_five_in_region G F R (by omega)
      omega) (cc4_display_degree_sum G F T ht) (sum_internal G F) hp
  exact_mod_cast h

/-- The region inequality with the actual graph counts. No tree is needed
for the empty graph or when all vertices lie in one region. -/
theorem cc4_region_bound_of_steps (hC : IsCubic G) (hc : CyclicallyAtLeast G 4)
    (tree : Nonempty V → ∃ T : SimpleGraph ↥(cc4Regions G F), CC4Displays G F T)
    (localFacts : CC4RegionSteps G F) :
    Fintype.card V ≤ 4 * (5 * (cc4Pentagons G F).card) +
      22 * (cc4Internal G F).card + (cc4EvenVertices G F).card := by
  cases subsingleton_or_nontrivial ↥(cc4Regions G F) with
  | inl hs =>
    have he : cc4Internal G F = F.val := by
      exact Subset.antisymm (filter_subset _ _) fun e he =>
        (cc4_internal_iff G F e he).mpr fun _ _ _ _ => hs.elim _ _
    rw [he, ← matching_card_eq G F]
    omega
  | inr hn =>
    have : Nonempty V := by
      obtain ⟨R⟩ := (inferInstance : Nonempty ↥(cc4Regions G F))
      obtain ⟨v, _, _⟩ := mem_image.mp R.property
      exact ⟨v⟩
    obtain ⟨T, ht⟩ := tree this
    have hcount := cc4_region_count_of_steps G F hC hc T ht localFacts
    have hv := sum_vertices G F univ
    simp only [univ_inter, card_univ] at hv
    have total := cc4_sum_region_bounds (cc4EvenTwoRegions G F T)
      (fun R => R.val.card) (fun R => T.degree R) (fun R => (cc4LocalEdges G F R).card)
      (fun R => (cc4EvenVertices G F ∩ R.val).card)
      _ (cc4Pentagons G F).card _ _ (by
        intro R
        have hinc := localFacts.incidence T ht R
        refine ⟨by omega, by omega, by omega, fun hr => ?_⟩
        obtain ⟨hd, hsub⟩ := (mem_filter.mp hr).2
        rw [inter_eq_right.mpr hsub, hd]
        simp)
      hv (cc4_display_degree_sum G F T ht) (sum_internal G F)
      (sum_vertices G F (cc4EvenVertices G F)) (by exact_mod_cast hcount)
    omega

end SnarkBounds
