module

public import SnarkBounds.CC4SevenQCutAdmissible
public import SnarkBounds.CC4SevenExactFourFibre
public import Cubic.Basic

@[expose] public section


/-!
# Exact cyclic connectivity four and girth five of the cc4 words

This module discharges the open obligation `CC4SevenOpenExactFour` of `CC4SevenEighths.lean`, which
is the exact statement of `lem:cc4-structure` in the extended-results manuscript: for every circular word
`W` over `{Q,N}` of length at least two, `G(W)` is cyclically exactly four-edge-connected and has
girth exactly five.

* Lower bounds (`SimpleGraph.CyclicallyAtLeast G 4`, `5 <= girth`) come from the closure lemma
  `cc4Seven_closure`, which uses the cut-admissibility of both poles and their pairwise nonadjacent
  terminals (no case analysis over the words is needed).
* Upper bounds: the pole at position `0` has a five-cycle (`cc4SevenQCycle5` for `Q`,
  `cc4NCycle5` for `N`), which lies in the composition, so the girth is at most five.  The fibre
  of position `0` is a cyclic shore; its complement contains the fibre of position `1`, which is
  cyclic as well.  Its boundary consists of the two junctions at positions `0` and `n-1` (four
  edges), so it is a cyclic cut of size exactly four.
-/

namespace SnarkBounds

open SimpleGraph Finset

/-- Every letter's pole contains a five-cycle. -/
theorem cc4Seven_pole_fiveCycle (L : CC4SevenLetter) :
    ∃ a : (cc4SevenPole L).Vertex, ∃ w : (cc4SevenPole L).graph.Walk a a,
      w.IsCycle ∧ w.length = 5 := by
  cases L
  · exact ⟨_, CC4SevenQGirth.cc4SevenQCycle5, CC4SevenQGirth.cc4SevenQCycle5_isCycle,
      CC4SevenQGirth.cc4SevenQCycle5_length⟩
  · exact ⟨_, cc4NCycle5, cc4NCycle5_isCycle, rfl⟩

/-- Open obligation `CC4SevenOpen.exactFour`, discharged: for every word of length at least two the
circular composition is cyclically exactly four-edge-connected and has girth exactly five. -/
theorem cc4SevenOpenExactFour_proved : CC4SevenOpenExactFour := by
  intro n _ hn W
  have hclos := cc4Seven_closure cc4SevenOpenQCutAdmissible_proved hn W
  obtain ⟨_, hg5, hlow⟩ := hclos
  have hpos : 0 < n := by omega
  let i0 : Fin n := ⟨0, hpos⟩
  let i1 : Fin n := ⟨1, by omega⟩
  have hi1 : i1 ≠ i0 := by
    intro h
    have := congrArg Fin.val h
    simp [i0, i1] at this
  obtain ⟨a0, w0, hw0, hl0⟩ := cc4Seven_pole_fiveCycle (W i0)
  obtain ⟨a1, w1, hw1, hl1⟩ := cc4Seven_pole_fiveCycle (W i1)
  -- the shore: the fibre of position 0
  let X := fourPolePositionFiber cc4SevenPole W i0
  have hX0 : ∀ x : (cc4SevenPole (W i0)).Vertex,
      (⟨i0, x⟩ : FourPoleWordVertex cc4SevenPole W) ∈ X := by
    intro x
    simp [X, fourPolePositionFiber]
  have hXc1 : ∀ x : (cc4SevenPole (W i1)).Vertex,
      (⟨i1, x⟩ : FourPoleWordVertex cc4SevenPole W) ∈ Finset.univ \ X := by
    intro x
    simp only [X, fourPolePositionFiber, Finset.mem_sdiff, Finset.mem_univ, Finset.mem_filter,
      true_and]
    intro h
    exact (hi1 h).elim
  have hcyc0 : SimpleGraph.cyclicShore (fourPoleCircularGraph cc4SevenPole W) X :=
    cyclicShore_of_fiber_cycle cc4SevenPole W i0 w0 hw0 X hX0
  have hcyc1 : SimpleGraph.cyclicShore (fourPoleCircularGraph cc4SevenPole W) (Finset.univ \ X) :=
    cyclicShore_of_fiber_cycle cc4SevenPole W i1 w1 hw1 (Finset.univ \ X) hXc1
  have hne0 : X.Nonempty := ⟨⟨i0, a0⟩, hX0 a0⟩
  have hne1 : (Finset.univ \ X).Nonempty := ⟨⟨i1, a1⟩, hXc1 a1⟩
  have hcut : SimpleGraph.IsCyclicCut (fourPoleCircularGraph cc4SevenPole W) X :=
    ⟨hne0, hne1, hcyc0, hcyc1⟩
  have hge : (SimpleGraph.edgeBoundary (fourPoleCircularGraph cc4SevenPole W) X).card ≤ 4 :=
    fourPole_fiber_boundary_card_le cc4SevenPole W i0
  have hle : 4 ≤ (SimpleGraph.edgeBoundary (fourPoleCircularGraph cc4SevenPole W) X).card :=
    hlow X hcut
  refine ⟨⟨hlow, X, hcut, le_antisymm hge hle⟩, le_antisymm ?_ hg5⟩
  have h5 := fourPole_girth_le_of_fiber_cycle cc4SevenPole W i0 w0 hw0
  rw [hl0] at h5
  exact h5

end SnarkBounds
