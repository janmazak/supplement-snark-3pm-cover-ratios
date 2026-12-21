module

public import SnarkBounds.CC5Dilution
public import SnarkBounds.CC5DilutionCutBound
public import Cubic.Basic

@[expose] public section


/-!
# Cyclic connectivity of the dilution graph

The dilution graph `cc5DilutionGraph x y t` has no cyclic cut of size below five
(`cc5DilutionGraph_cyclicallyAtLeastFive`, from the finite small-cut reflection
`cc5Dilution_smallCut_has_small_shore`), and has a cyclic five-cut. This module
collects the structure theorem `cc5_dilution_structure`.
-/

namespace SnarkBounds

open SimpleGraph Finset

theorem cc5DilutionGraph_cyclicallyAtLeastFive
    (x y t : Nat) (hx : 0 < x) (ht : 0 < t) (hbig : 8 <= 4 * t * x + 2 * t * y) :
    SimpleGraph.CyclicallyAtLeast (cc5DilutionGraph x y t) 5 := by
  intro X hcut
  by_contra hnot
  have hsmall : (SimpleGraph.edgeBoundary (cc5DilutionGraph x y t) X).card < 5 := by omega
  rcases cc5Dilution_smallCut_has_small_shore x y t hx ht hbig X hsmall with hX | hXc
  · exact (not_cyclicShore_of_card_le_two
      (cc5DilutionGraph x y t) X hX) hcut.2.2.1
  · exact (not_cyclicShore_of_card_le_two (cc5DilutionGraph x y t)
      (Finset.univ \ X) hXc) hcut.2.2.2

theorem cc5DilutionFirstPoleShore_isCyclicCut
    (x y t : Nat) (hx : 0 < x) (ht : 0 < t) :
    SimpleGraph.IsCyclicCut (cc5DilutionGraph x y t)
      (cc5DilutionFirstPoleShore x y t hx ht) := by
  exact isCyclicCut_of_induced_cycles (cc5DilutionGraph x y t)
    (cc5DilutionFirstPoleShore x y t hx ht)
    (cc5DilutionFirstPoleInducedCycle5 x y t hx ht)
    (cc5DilutionFirstPoleInducedCycle5_isCycle x y t hx ht)
    (cc5DilutionFirstPoleBInducedCycle5 x y t hx ht)
    (cc5DilutionFirstPoleBInducedCycle5_isCycle x y t hx ht)

lemma cc5DilutionFirstPoleShore_mem_iff (x y t : Nat) (hx : 0 < x) (ht : 0 < t)
    (z : CC5DilutionVertex x y t) :
    z ∈ cc5DilutionFirstPoleShore x y t hx ht ↔
      z.1.val = 0 ∧ z.2.1 = CC5Side.A := by
  have hcount := cc5DilutionColumnCount_pos x y t hx ht
  let i0 : Fin (cc5DilutionColumnCount x y t) := ⟨0, hcount⟩
  have hi : cc5DilutionWord x y t i0 = .active := by
    dsimp [cc5DilutionWord, i0]
    have hpos : (0 : Nat) < 4 * t * x := by positivity
    simp [hpos]
  rw [cc5DilutionFirstPoleShore, Finset.mem_map]
  constructor
  · rintro ⟨u, _, rfl⟩
    dsimp [cc5DilutionFirstPoleEmbedding]
    exact ⟨rfl, rfl⟩
  · intro ⟨h0, hA⟩
    have hz1 : z.1 = i0 := Fin.ext h0
    rcases z with ⟨i, side, u⟩
    dsimp at h0 hA hz1
    subst hz1 hA
    obtain ⟨u', rfl⟩ := cc5DilutionActiveCast_surjective hi u
    exact ⟨u', Finset.mem_univ _, rfl⟩

theorem cc5DilutionFirstPoleShore_boundary_eq
    (x y t : Nat) (hx : 0 < x) (ht : 0 < t) :
    SimpleGraph.edgeBoundary (cc5DilutionGraph x y t) (cc5DilutionFirstPoleShore x y t hx ht) =
      Finset.univ.image (fun s : DTerminal =>
        haveI : NeZero (cc5DilutionColumnCount x y t) :=
          ⟨Nat.ne_of_gt (cc5DilutionColumnCount_pos x y t hx ht)⟩
        s(cc5DilutionFirstPoleEmbedding x y t hx ht (dTerminalVertex s),
          cc5DilutionExternalNeighbor x y t ⟨0, cc5DilutionColumnCount_pos x y t hx ht⟩ .A s)) := by
  have : NeZero (cc5DilutionColumnCount x y t) :=
    ⟨Nat.ne_of_gt (cc5DilutionColumnCount_pos x y t hx ht)⟩
  have hcount := cc5DilutionColumnCount_pos x y t hx ht
  let i0 : Fin (cc5DilutionColumnCount x y t) := ⟨0, hcount⟩
  have hi : cc5DilutionWord x y t i0 = .active := by
    dsimp [cc5DilutionWord, i0]
    have hpos : (0 : Nat) < 4 * t * x := by positivity
    simp [hpos]
  ext e
  rw [SimpleGraph.edgeBoundary, Finset.mem_filter, Finset.mem_image]
  constructor
  · rintro ⟨he, u, hu, w, hw, heq⟩
    have hadj : (cc5DilutionGraph x y t).Adj u w := by
      rw [← mem_edgeSet, ← mem_edgeFinset, ← heq]
      exact he
    rw [cc5DilutionFirstPoleShore_mem_iff] at hu
    have hu_val : u.1 = i0 := Fin.ext hu.1
    have hu_side : u.2.1 = .A := hu.2
    rcases u with ⟨i_u, side_u, vert_u⟩
    dsimp at hu_val hu_side
    subst hu_val hu_side
    obtain ⟨u_orig, rfl⟩ := cc5DilutionActiveCast_surjective hi vert_u
    have hw_mem : w ∈ (cc5DilutionGraph x y t).neighborFinset ⟨i0, .A, cc5DilutionActiveCast hi u_orig⟩ :=
      (SimpleGraph.mem_neighborFinset _ _ _).mpr hadj
    rw [cc5Dilution_neighborFinset_union_internal_external x y t hx ht i0 .A (cc5DilutionActiveCast hi u_orig)] at hw_mem
    rw [Finset.mem_union] at hw_mem
    rcases hw_mem with hw_int | hw_ext
    · rw [cc5DilutionInternalNeighbors, Finset.mem_image] at hw_int
      obtain ⟨v_local, -, rfl⟩ := hw_int
      have hw_in_shore : (⟨i0, .A, v_local⟩ : CC5DilutionVertex x y t) ∈
          cc5DilutionFirstPoleShore x y t hx ht := by
        rw [cc5DilutionFirstPoleShore_mem_iff]
        exact ⟨rfl, rfl⟩
      exact False.elim (hw hw_in_shore)
    · by_cases hterm : ∃ s : DTerminal, u_orig = dTerminalVertex s
      · obtain ⟨s, rfl⟩ := hterm
        have hterm_cast := cc5DilutionActiveCast_terminal hi s
        rw [hterm_cast] at hw_ext
        rw [cc5DilutionExternalNeighbors_eq_singleton_terminal x y t hx ht i0 .A s,
          Finset.mem_singleton] at hw_ext
        subst hw_ext
        refine ⟨s, Finset.mem_univ _, ?_⟩
        have hemb_eq : cc5DilutionFirstPoleEmbedding x y t hx ht (dTerminalVertex s) =
            ⟨i0, .A, cc5DilutionActiveCast hi (dTerminalVertex s)⟩ := rfl
        rw [hemb_eq, heq]
      · have hu_not : ∀ s : DTerminal, (cc5DilutionActiveCast hi u_orig) ≠
            cc5DilutionTerminal (cc5DilutionWord x y t i0) s := by
          intro s hs
          rw [← cc5DilutionActiveCast_terminal hi s] at hs
          exact hterm ⟨s, cc5DilutionActiveCast_injective hi hs⟩
        rw [cc5DilutionExternalNeighbors_eq_empty_nonterminal x y t hx ht i0 .A
          (cc5DilutionActiveCast hi u_orig) hu_not] at hw_ext
        simp at hw_ext
  · rintro ⟨s, -, rfl⟩
    have hu_in : (cc5DilutionFirstPoleEmbedding x y t hx ht (dTerminalVertex s)) ∈
        cc5DilutionFirstPoleShore x y t hx ht := by
      rw [cc5DilutionFirstPoleShore_mem_iff]
      exact ⟨rfl, rfl⟩
    have hw_out : (cc5DilutionExternalNeighbor x y t i0 .A s) ∉
        cc5DilutionFirstPoleShore x y t hx ht := by
      rw [cc5DilutionFirstPoleShore_mem_iff]
      intro ⟨_, hA⟩
      have hB : (cc5DilutionExternalNeighbor x y t i0 .A s).2.1 = .B := by cases s <;> rfl
      rw [hB] at hA
      cases hA
    have hjoin := cc5DilutionJoiningRel_forward x y t i0 .A s
    have hside_ne := cc5DilutionJoiningRel_side_ne hjoin
    have hne : (⟨i0, .A, cc5DilutionTerminal (cc5DilutionWord x y t i0) s⟩ : CC5DilutionVertex x y t) ≠
        cc5DilutionExternalNeighbor x y t i0 .A s := by
      intro hcon
      exact hside_ne (cc5DilutionSide_eq_of_eq hcon)
    have hadj : (cc5DilutionGraph x y t).Adj
        ⟨i0, .A, cc5DilutionTerminal (cc5DilutionWord x y t i0) s⟩
        (cc5DilutionExternalNeighbor x y t i0 .A s) := by
      rw [cc5DilutionGraph_eq_fromRel x y t, SimpleGraph.fromRel_adj]
      exact ⟨hne, Or.inl (Or.inr hjoin)⟩
    have hterm_cast := cc5DilutionActiveCast_terminal hi s
    have hemb_eq : cc5DilutionFirstPoleEmbedding x y t hx ht (dTerminalVertex s) =
        ⟨i0, .A, cc5DilutionTerminal (cc5DilutionWord x y t i0) s⟩ := by
      have h_def : cc5DilutionFirstPoleEmbedding x y t hx ht (dTerminalVertex s) =
          ⟨⟨0, hcount⟩, .A, cc5DilutionActiveCast hi (dTerminalVertex s)⟩ := rfl
      rw [h_def, hterm_cast]
    refine ⟨?_, ⟨_, hu_in, _, hw_out, rfl⟩⟩
    rw [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet]
    rw [hemb_eq]
    exact hadj

theorem cc5DilutionFirstPoleShore_boundary_card
    (x y t : Nat) (hx : 0 < x) (ht : 0 < t) :
    (SimpleGraph.edgeBoundary (cc5DilutionGraph x y t) (cc5DilutionFirstPoleShore x y t hx ht)).card = 5 := by
  have : NeZero (cc5DilutionColumnCount x y t) :=
    ⟨Nat.ne_of_gt (cc5DilutionColumnCount_pos x y t hx ht)⟩
  have hcount := cc5DilutionColumnCount_pos x y t hx ht
  let i0 : Fin (cc5DilutionColumnCount x y t) := ⟨0, hcount⟩
  rw [cc5DilutionFirstPoleShore_boundary_eq x y t hx ht]
  rw [Finset.card_image_of_injective]
  · decide
  · intro a b hab
    rw [Sym2.eq_iff] at hab
    have hi : cc5DilutionWord x y t i0 = .active := by
      dsimp [cc5DilutionWord, i0]
      have hpos : (0 : Nat) < 4 * t * x := by positivity
      simp [hpos]
    rcases hab with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · have hterm_eq := (cc5DilutionFirstPoleEmbedding x y t hx ht).injective h1
      exact dTerminalVertex_injective hterm_eq
    · have hside1 : (cc5DilutionFirstPoleEmbedding x y t hx ht (dTerminalVertex a)).2.1 = .A := rfl
      have hside2 : (cc5DilutionExternalNeighbor x y t i0 .A b).2.1 = .B := by cases b <;> rfl
      have hcon : CC5Side.A = CC5Side.B := by
        have heq := cc5DilutionSide_eq_of_eq h1
        exact hside1.symm.trans (heq.trans hside2)
      cases hcon

theorem cc5DilutionGraph_hasCyclicFiveCut
    (x y t : Nat) (hx : 0 < x) (ht : 0 < t) :
    ∃ X : Finset (CC5DilutionVertex x y t),
      SimpleGraph.IsCyclicCut (cc5DilutionGraph x y t) X ∧
        (SimpleGraph.edgeBoundary (cc5DilutionGraph x y t) X).card = 5 :=
  ⟨cc5DilutionFirstPoleShore x y t hx ht,
    cc5DilutionFirstPoleShore_isCyclicCut x y t hx ht,
    cc5DilutionFirstPoleShore_boundary_card x y t hx ht⟩

theorem cc5DilutionGraph_cyclicallyExactly
    (x y t : Nat) (hx : 0 < x) (ht : 0 < t) (hbig : 8 <= 4 * t * x + 2 * t * y) :
    SimpleGraph.CyclicallyExactly (cc5DilutionGraph x y t) 5 :=
  ⟨cc5DilutionGraph_cyclicallyAtLeastFive x y t hx ht hbig,
    cc5DilutionGraph_hasCyclicFiveCut x y t hx ht⟩

theorem cc5DilutionGraph_vertex_card (x y t : Nat) :
    Fintype.card (CC5DilutionVertex x y t) = 200 * t * x + 28 * t * y :=
  cc5DilutionGraph_vertex_card_eq x y t

theorem cc5DilutionGraph_vertex_card_strictMono
    (x y t t' : Nat) (hx : 0 < x) (htt : t < t') :
    Fintype.card (CC5DilutionVertex x y t) <
      Fintype.card (CC5DilutionVertex x y t') := by
  rw [cc5DilutionGraph_vertex_card, cc5DilutionGraph_vertex_card]
  have hpos : 0 < 200 * x + 28 * y := by omega
  nlinarith

theorem cc5_dilution_structure (x y t : Nat) (hx : 0 < x) (ht : 0 < t)
    (hbig : 8 <= 4 * t * x + 2 * t * y) :
    IsCubic (cc5DilutionGraph x y t) ∧
      (cc5DilutionGraph x y t).girth = 5 ∧
      SimpleGraph.CyclicallyExactly (cc5DilutionGraph x y t) 5 :=
  ⟨cc5DilutionGraph_cubic x y t hx ht, cc5DilutionGraph_girth x y t hx ht,
    cc5DilutionGraph_cyclicallyExactly x y t hx ht hbig⟩

end SnarkBounds
