module

public import SnarkBounds.CC4SevenQPole
public import SnarkBounds.CC4SevenQShore
public import SnarkBounds.CC4SevenQMask
public import SnarkBounds.Boundary
public import Cubic.Basic

@[expose] public section


/-!
# Edge boundaries of vertex sets of the pole `Q`

A vertex set `X` of `Q` is coded by the bit mask `maskOf X`.  The edge boundary of `X` in the
pole graph has exactly `cutpart (maskOf X) 32` edges (`boundary_card_eq_cutpart`), where
`cutpart` is the bit-level cut count of `CC4SevenQShore`.  Consequently every vertex set with at
most three boundary edges is one of the 90 masks of `shoreList` (`mem_shoreList_of_card_le`).
-/

namespace SnarkBounds.CC4SevenQCut

open SimpleGraph Finset SnarkBounds.CC4SevenQLocal SnarkBounds.CC4SevenQShore
  SnarkBounds.CC4SevenMask

/-- The bit mask of a vertex set of `Q`: bit `i` is set iff vertex `i` lies in `X`. -/
def maskOf (X : Finset (Fin 32)) : Nat :=
  pow2Sum (fun i => decide (∃ v ∈ X, v.val = i)) 32

/-- The vertex set coded by a mask. -/
def shoreSet (m : Nat) : Finset (Fin 32) :=
  Finset.univ.filter fun v => m.testBit v.val

theorem maskOf_lt (X : Finset (Fin 32)) : maskOf X < 2 ^ 32 :=
  pow2Sum_lt _ 32

theorem maskOf_testBit (X : Finset (Fin 32)) (v : Fin 32) :
    (maskOf X).testBit v.val = decide (v ∈ X) := by
  have hiff : (∃ w ∈ X, w.val = v.val) ↔ v ∈ X :=
    ⟨fun ⟨w, hw, e⟩ => (Fin.ext e) ▸ hw, fun h => ⟨v, h, rfl⟩⟩
  unfold maskOf
  rw [pow2Sum_testBit]
  simp only [v.isLt, decide_true, Bool.true_and]
  congr 1
  exact propext hiff

theorem shoreSet_maskOf (X : Finset (Fin 32)) : shoreSet (maskOf X) = X := by
  ext v
  simp [shoreSet, maskOf_testBit]

theorem cc4SevenQ_edgeFinset : cc4SevenQPole.graph.edgeFinset = cc4SevenQEdges :=
  Cubic.GraphData.graphOfEdgeFinset_edgeFinset cc4SevenQEdges (by decide +kernel)

/-- The internal edges of `Q` as a list of `Sym2`, in the bit order of `qEdges`. -/
theorem cc4SevenQEdges_eq_list :
    cc4SevenQEdges = (qEdges.map fun p : Nat × Nat => s(Fin.ofNat 32 p.1, Fin.ofNat 32 p.2)).toFinset := by
  decide +kernel

/-- The count of a decidable predicate on a duplicate-free list equals the card of the filtered
finset. -/
theorem card_filter_toFinset_eq {α : Type*} [DecidableEq α] (L : List α) (hL : L.Nodup)
    (P : α → Prop) [DecidablePred P] :
    (L.toFinset.filter P).card = L.countP (fun e => decide (P e)) := by
  have h : L.toFinset.filter P = (L.filter (fun e => decide (P e))).toFinset := by
    ext e
    simp
  rw [h, List.toFinset_card_of_nodup (hL.filter _), List.countP_eq_length_filter]

theorem qEdges_map_nodup :
    (qEdges.map fun p : Nat × Nat => s(Fin.ofNat 32 p.1, Fin.ofNat 32 p.2)).Nodup := by
  decide +kernel

/-- Crossing test for one edge `s(a,b)`: some representative lies in `X` and the other outside. -/
theorem cross_iff (X : Finset (Fin 32)) (a b : Fin 32) :
    (∃ u ∈ X, ∃ w ∉ X, s(a, b) = s(u, w)) ↔ ¬ ((a ∈ X) ↔ (b ∈ X)) := by
  constructor
  · rintro ⟨u, hu, w, hw, h⟩
    rcases Sym2.eq_iff.mp h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · tauto
    · tauto
  · intro h
    by_cases ha : a ∈ X
    · have hb : b ∉ X := by tauto
      exact ⟨a, ha, b, hb, rfl⟩
    · have hb : b ∈ X := by tauto
      exact ⟨b, hb, a, ha, Sym2.eq_swap⟩

/-- The edge boundary of a vertex set, as a filter of the internal edges of `Q`. -/
theorem boundary_eq_filter (X : Finset (Fin 32)) :
    SimpleGraph.edgeBoundary cc4SevenQPole.graph X =
      cc4SevenQEdges.filter (fun e => ∃ u ∈ X, ∃ w ∉ X, e = s(u, w)) := by
  unfold SimpleGraph.edgeBoundary
  rw [cc4SevenQ_edgeFinset]
  congr 1

theorem fin_ofNat_eq (i : Nat) (h : i < 32) : Fin.ofNat 32 i = ⟨i, h⟩ :=
  Fin.ext (by simp [Fin.ofNat, Nat.mod_eq_of_lt h])

/-- The boundary of `X` counts the edges of `qEdges` crossing the mask of `X`. -/
theorem boundary_card_eq_cutpart (X : Finset (Fin 32)) :
    (SimpleGraph.edgeBoundary cc4SevenQPole.graph X).card = cutpart (maskOf X) 32 := by
  rw [boundary_eq_filter, cc4SevenQEdges_eq_list,
    card_filter_toFinset_eq _ qEdges_map_nodup, List.countP_map]
  unfold cutpart
  apply List.countP_congr
  intro p hp
  have hlt := qEdges_order p hp
  have hp1 : p.1 < 32 := by omega
  have hp2 : p.2 < 32 := hlt.2
  have hdec : decide (p.2 < 32) = true := decide_eq_true hp2
  simp only [Function.comp_apply, fin_ofNat_eq p.1 hp1, fin_ofNat_eq p.2 hp2,
    hdec, Bool.true_and, cross_iff]
  have ha := maskOf_testBit X ⟨p.1, hp1⟩
  have hb := maskOf_testBit X ⟨p.2, hp2⟩
  rw [ha, hb]
  by_cases hA : (⟨p.1, hp1⟩ : Fin 32) ∈ X <;> by_cases hB : (⟨p.2, hp2⟩ : Fin 32) ∈ X <;>
    simp [hA, hB]

/-- Every vertex set with at most three boundary edges is listed in `shoreList`. -/
theorem mem_shoreList_of_card_le (X : Finset (Fin 32))
    (h : (SimpleGraph.edgeBoundary cc4SevenQPole.graph X).card ≤ 3) :
    (maskOf X, (SimpleGraph.edgeBoundary cc4SevenQPole.graph X).card) ∈ shoreList := by
  have hc : cutpart (maskOf X) 32 ≤ 3 := by
    rw [← boundary_card_eq_cutpart]
    exact h
  have := shore_mem (maskOf X) (maskOf_lt X) hc
  rwa [boundary_card_eq_cutpart]

end SnarkBounds.CC4SevenQCut
