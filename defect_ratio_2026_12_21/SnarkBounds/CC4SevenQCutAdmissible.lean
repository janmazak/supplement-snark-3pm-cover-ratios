module

public import SnarkBounds.CC4SevenQCutShores
public import SnarkBounds.CC4SevenQGirth
public import SnarkBounds.CC4SevenEighths
public import Cubic.Basic

@[expose] public section


/-!
# Cut-admissibility of the pole `Q = (2,9; 20,30)`

`cc4SevenQ_cutAdmissible` proves `CutAdmissibleFourPole cc4SevenQPole`, which is the content of the
open obligation `CC4SevenOpenQCutAdmissible` of `CC4SevenEighths.lean`
(discharged as `cc4SevenOpenQCutAdmissible_proved`).  The fields are:

* well-formedness and cubic completion (`CC4SevenQPole`);
* connectivity and bridgelessness, from "every proper nonempty vertex set has at least two
  boundary edges" (`connected_of_boundary_pos`, `hasNoBridge_of_boundary_two`);
* girth five (`CC4SevenQGirth`);
* the two-cut and three-cut conditions, from the shore list (`CC4SevenQCutShores`).

The generic lemmas at the top hold for any finite simple graph.
-/

namespace SnarkBounds

open SimpleGraph Finset

/-- A finite graph in which every proper nonempty vertex set has a boundary edge is connected. -/
theorem connected_of_boundary_pos {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (h : ∀ X : Finset V, X.Nonempty → (Finset.univ \ X).Nonempty → 0 < (SimpleGraph.edgeBoundary G X).card) :
    G.Connected := by
  have hpre : G.Preconnected := by
    intro u v
    by_contra hne
    have hu : u ∈ Finset.univ.filter (fun w => G.Reachable u w) := by
      simp
    have hv : v ∈ Finset.univ \ Finset.univ.filter (fun w => G.Reachable u w) := by
      simp [hne]
    obtain ⟨e, he⟩ := Finset.card_pos.mp (h _ ⟨u, hu⟩ ⟨v, hv⟩)
    simp only [SimpleGraph.edgeBoundary, mem_filter, mem_univ, true_and] at he
    obtain ⟨hmem, x, hx, y, hy, rfl⟩ := he
    have hadj : G.Adj x y := by
      rw [mem_edgeFinset, mem_edgeSet] at hmem
      exact hmem
    exact hy (hx.trans hadj.reachable)
  exact ⟨hpre⟩

/-- A finite graph in which every proper nonempty vertex set has at least two boundary edges has
no bridge. -/
theorem hasNoBridge_of_boundary_two {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (h : ∀ X : Finset V, X.Nonempty → (Finset.univ \ X).Nonempty → 2 ≤ (SimpleGraph.edgeBoundary G X).card) :
    SimpleGraph.HasNoBridge G := by
  intro e he hbr
  induction e using Sym2.inductionOn with
  | hf u v =>
    have hnr : ¬ (G.deleteEdges {s(u, v)}).Reachable u v := isBridge_iff.mp hbr
    set H : SimpleGraph V := G.deleteEdges {s(u, v)} with hH
    have hu : u ∈ Finset.univ.filter (fun w => H.Reachable u w) := by
      simp
    have hv : v ∈ Finset.univ \ Finset.univ.filter (fun w => H.Reachable u w) := by
      simp [hnr]
    have hsub : SimpleGraph.edgeBoundary G (Finset.univ.filter (fun w => H.Reachable u w)) ⊆ {s(u, v)} := by
      intro e' he'
      simp only [SimpleGraph.edgeBoundary, mem_filter, mem_univ, true_and] at he'
      obtain ⟨hmem, x, hx, y, hy, rfl⟩ := he'
      rw [mem_singleton]
      by_contra hne
      have hadjG : G.Adj x y := by
        rw [mem_edgeFinset, mem_edgeSet] at hmem
        exact hmem
      have hadjH : H.Adj x y := by
        rw [hH, deleteEdges_adj]
        exact ⟨hadjG, fun hm => hne (Set.mem_singleton_iff.mp hm)⟩
      exact hy (hx.trans hadjH.reachable)
    have hcard := Finset.card_le_card hsub
    rw [card_singleton] at hcard
    have := h _ ⟨u, hu⟩ ⟨v, hv⟩
    omega

/-- The two-cut condition of `Q`, from the shore list. -/
theorem cc4SevenQ_twoCut (X : Finset (Fin 32))
    (hX : (SimpleGraph.edgeBoundary cc4SevenQPole.graph X).card = 2) :
    (cc4SevenQPole.CutIsolatesTerminal X ∨ cc4SevenQPole.CutSplitsTerminalsTwoTwo X) := by
  have hle : (SimpleGraph.edgeBoundary cc4SevenQPole.graph X).card ≤ 3 := by omega
  have hm := CC4SevenQCut.mem_shoreList_of_card_le X hle
  rw [hX] at hm
  have key := CC4SevenQCut.shore_two_cut _ hm rfl
  dsimp only at key
  rw [CC4SevenQCut.shoreSet_maskOf] at key
  unfold FourPole.CutIsolatesTerminal FourPole.CutSplitsTerminalsTwoTwo
  rw [CC4SevenQCut.cc4SevenQ_terminals_eq]
  exact key

/-- The three-cut condition of `Q`, from the shore list. -/
theorem cc4SevenQ_threeCut (X : Finset (Fin 32))
    (hX : (SimpleGraph.edgeBoundary cc4SevenQPole.graph X).card = 3)
    (hT : cc4SevenQPole.terminals ⊆ X ∨ cc4SevenQPole.terminals ⊆ Finset.univ \ X) :
    cc4SevenQPole.CutIsolatesNonterminalOppositeAllTerminals X := by
  have hle : (SimpleGraph.edgeBoundary cc4SevenQPole.graph X).card ≤ 3 := by omega
  have hm := CC4SevenQCut.mem_shoreList_of_card_le X hle
  rw [hX] at hm
  rw [CC4SevenQCut.cc4SevenQ_terminals_eq] at hT
  have hT' : ({2, 9, 20, 30} : Finset (Fin 32)) ⊆ CC4SevenQCut.shoreSet (CC4SevenQCut.maskOf X) ∨
      ({2, 9, 20, 30} : Finset (Fin 32)) ⊆
        Finset.univ \ CC4SevenQCut.shoreSet (CC4SevenQCut.maskOf X) := by
    rw [CC4SevenQCut.shoreSet_maskOf]
    exact hT
  have key := CC4SevenQCut.shore_three_cut _ hm rfl hT'
  dsimp only at key
  rw [CC4SevenQCut.shoreSet_maskOf] at key
  unfold FourPole.CutIsolatesNonterminalOppositeAllTerminals
  rw [CC4SevenQCut.cc4SevenQ_terminals_eq]
  exact key

/-- Every proper nonempty vertex set of `Q` has at least two boundary edges. -/
theorem cc4SevenQ_boundary_two (X : Finset (Fin 32)) (hX : X.Nonempty)
    (hX' : (Finset.univ \ X).Nonempty) :
    2 ≤ (SimpleGraph.edgeBoundary cc4SevenQPole.graph X).card := by
  by_contra hlt
  have hle : (SimpleGraph.edgeBoundary cc4SevenQPole.graph X).card ≤ 3 := by omega
  have hle1 : (SimpleGraph.edgeBoundary cc4SevenQPole.graph X).card ≤ 1 := by omega
  have hm := CC4SevenQCut.mem_shoreList_of_card_le X hle
  have key := CC4SevenQCut.shore_small_cut _ hm hle1
  dsimp only at key
  rcases key with h0 | hfull
  · have hs := CC4SevenQCut.shoreSet_maskOf X
    rw [h0, CC4SevenQCut.shoreSet_zero] at hs
    rw [← hs] at hX
    simp at hX
  · have hs := CC4SevenQCut.shoreSet_maskOf X
    rw [hfull, CC4SevenQCut.shoreSet_full] at hs
    rw [← hs] at hX'
    simp at hX'

/-- The open obligation `CC4SevenOpenQCutAdmissible`: `Q` is cut-admissible. -/
theorem cc4SevenQ_cutAdmissible : CutAdmissibleFourPole cc4SevenQPole := by
  have hcut : ∀ X : Finset (Fin 32), X.Nonempty → (Finset.univ \ X).Nonempty →
      0 < (SimpleGraph.edgeBoundary cc4SevenQPole.graph X).card := fun X h1 h2 => by
    have := cc4SevenQ_boundary_two X h1 h2
    omega
  refine ⟨cc4SevenQ_wellFormed, cc4SevenQ_cubicCompletion, ?_,
    CC4SevenQGirth.cc4SevenQ_five_le_girth, ?_, ?_, ?_⟩
  · exact connected_of_boundary_pos cc4SevenQPole.graph hcut
  · exact hasNoBridge_of_boundary_two cc4SevenQPole.graph
      (fun X h1 h2 => cc4SevenQ_boundary_two X h1 h2)
  · intro X hX
    exact cc4SevenQ_twoCut X hX
  · intro X hX hT
    exact cc4SevenQ_threeCut X hX hT

/-- The open obligation `CC4SevenOpenQCutAdmissible` of `CC4SevenEighths.lean`, discharged. -/
theorem cc4SevenOpenQCutAdmissible_proved : CC4SevenOpenQCutAdmissible :=
  cc4SevenQ_cutAdmissible

end SnarkBounds
