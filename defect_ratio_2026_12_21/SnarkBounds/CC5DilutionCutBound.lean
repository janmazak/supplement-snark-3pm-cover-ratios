module

public import SnarkBounds.CC5DilutionMaskRelate
public import SnarkBounds.CC5DilutionCutState
public import SnarkBounds.CC5MixedAutomaton
public import SnarkBounds.CC5MixedCyclic
public import Cubic.Basic
public import SnarkBounds.CC5CutReflect

@[expose] public section


/-!
# Small cuts of the mixed dilution graph

A shore `X` of the dilution graph with fewer than five boundary edges has a shore
of at most two vertices or a complement of at most two vertices. The column
states `wdSt X i` form a closed word whose cyclic cost is the boundary size
(telescoping of `CC5DilutionCutState`), whose total size and complement size are
`|X|` and `|V \ X|`, and whose states are realized in the checked table
(`CC5MixedAutomaton.closed_word_small`).
-/

namespace SnarkBounds
namespace CC5DilutionCutBound

open Finset SimpleGraph SnarkBounds.CC5MixedPole SnarkBounds.CC5DilutionColumnIndex
  SnarkBounds.CC5DilutionInternalCount SnarkBounds.CC5DilutionMaskRelate
  SnarkBounds.CC5MixedAutomaton SnarkBounds.CC5MixedCyclic SnarkBounds.CC5MixedCycle

open scoped Classical

variable {x y t : Nat}

theorem list_sum_range (f : Nat → Nat) (n : Nat) :
    ((List.range n).map f).sum = ∑ i ∈ Finset.range n, f i := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ, List.map_append, List.sum_append, ih, Finset.sum_range_succ]
    simp

/-- Per column: the local charge of a column state is its internal cut plus its rung. -/
theorem locS_wdSt (hx : 0 < x) (ht : 0 < t) [NeZero (cc5DilutionColumnCount x y t)]
    (X : Finset (CC5DilutionVertex x y t))
    (c : Fin (cc5DilutionColumnCount x y t)) :
    locS (wdSt X c.val) =
      (d5cBndInternal x y t c X).card + (if d5cSRungCutP x y t c X then 1 else 0) := by
  rw [rung_wdSt X c, internal_card_col hx ht c X (colMask X c .A) (colMask X c .B)
    (colMask_spec X c .A) (colMask_spec X c .B), wdSt_col]
  simp only [locS, mkSt]

/-- Per column: the transition cost of the telescope is the rung plus the lanes. -/
theorem trans_eq [NeZero (cc5DilutionColumnCount x y t)]
    (X : Finset (CC5DilutionVertex x y t))
    (c : Fin (cc5DilutionColumnCount x y t)) :
    d5cSTransCost x y t c X =
      (if d5cSRungCutP x y t c X then 1 else 0) +
        ∑ l : Fin 4, (if d5cSLaneCutP x y t c X l then 1 else 0) := by
  unfold d5cSTransCost
  rw [Finset.card_filter]

/-- The global boundary as the sum of column local charges and transition costs. -/
theorem card_boundary_eq (hx : 0 < x) (ht : 0 < t) [NeZero (cc5DilutionColumnCount x y t)]
    (X : Finset (CC5DilutionVertex x y t)) :
    (SimpleGraph.edgeBoundary (cc5DilutionGraph x y t) X).card =
      ∑ c : Fin (cc5DilutionColumnCount x y t), locS (wdSt X c.val) +
        ∑ c : Fin (cc5DilutionColumnCount x y t),
          conn (wdSt X c.val) (wdSt X (cc5DilutionNext x y t c).val) := by
  have hsum : (SimpleGraph.edgeBoundary (cc5DilutionGraph x y t) X).card =
      ∑ c : Fin (cc5DilutionColumnCount x y t),
        ((d5cBndInternal x y t c X).card + (d5cSBndRung x y t c X).card +
          (d5cSBndOutLane x y t c X).card) :=
    d5cBnd_card_sum_proved x y t hx ht X
  have htel := d5cSCost_telescope_proved x y t hx ht X
    (fun c => (d5cBndInternal x y t c X).card) hsum
  rw [htel, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro c _
  rw [trans_eq, locS_wdSt hx ht X c, conn_wdSt X c]
  omega


/-- Cyclic cost of the column word is the boundary size. -/
theorem cyc_wdSt_eq (hx : 0 < x) (ht : 0 < t) [NeZero (cc5DilutionColumnCount x y t)]
    (X : Finset (CC5DilutionVertex x y t)) :
    cyc cost ((List.range (cc5DilutionColumnCount x y t)).map (wdSt X)) =
      (SimpleGraph.edgeBoundary (cc5DilutionGraph x y t) X).card := by
  have hN : 0 < cc5DilutionColumnCount x y t := Nat.pos_of_ne_zero (NeZero.ne _)
  have hc : cost = fun s t' => conn s t' + locS t' := rfl
  rw [hc, cyc_split conn locS (wdSt X) _ hN, card_boundary_eq hx ht X]
  have hA : ∑ c : Fin (cc5DilutionColumnCount x y t), locS (wdSt X c.val) =
      ∑ i ∈ Finset.range (cc5DilutionColumnCount x y t), locS (wdSt X i) :=
    Fin.sum_univ_eq_sum_range (fun i => locS (wdSt X i)) _
  have hB : ∑ c : Fin (cc5DilutionColumnCount x y t),
      conn (wdSt X c.val) (wdSt X ((c.val + 1) % cc5DilutionColumnCount x y t)) =
      ∑ i ∈ Finset.range (cc5DilutionColumnCount x y t),
        conn (wdSt X i) (wdSt X ((i + 1) % cc5DilutionColumnCount x y t)) :=
    Fin.sum_univ_eq_sum_range
      (fun i => conn (wdSt X i) (wdSt X ((i + 1) % cc5DilutionColumnCount x y t))) _
  have hC : ∑ c : Fin (cc5DilutionColumnCount x y t),
      conn (wdSt X c.val) (wdSt X (cc5DilutionNext x y t c).val) =
      ∑ c : Fin (cc5DilutionColumnCount x y t),
        conn (wdSt X c.val) (wdSt X ((c.val + 1) % cc5DilutionColumnCount x y t)) := rfl
  rw [hC, hA, hB]
  omega

/-- Column states of the word lie in the checked table. -/
theorem mem_word [NeZero (cc5DilutionColumnCount x y t)]
    (X : Finset (CC5DilutionVertex x y t))
    (hcc : cyc cost ((List.range (cc5DilutionColumnCount x y t)).map (wdSt X)) ≤ 4) :
    ∀ z ∈ (List.range (cc5DilutionColumnCount x y t)).map (wdSt X),
      z ∈ CC5MixedAutomaton.stateList := by
  have hN : 0 < cc5DilutionColumnCount x y t := Nat.pos_of_ne_zero (NeZero.ne _)
  intro z hz
  obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hz
  rw [List.mem_range] at hi
  have hc : cost = fun s t' => conn s t' + locS t' := rfl
  have hloc : locS (wdSt X i) ≤ 4 := by
    rw [hc, cyc_split conn locS (wdSt X) _ hN] at hcc
    have hle : locS (wdSt X i) ≤ ∑ j ∈ Finset.range (cc5DilutionColumnCount x y t),
        locS (wdSt X j) :=
      Finset.single_le_sum (f := fun j => locS (wdSt X j)) (fun j _ => Nat.zero_le _)
        (Finset.mem_range.mpr hi)
    omega
  let c : Fin (cc5DilutionColumnCount x y t) := ⟨i, hi⟩
  have hcv : wdSt X i = wdSt X c.val := rfl
  rw [hcv] at hloc ⊢
  have hmk := wdSt_col X c
  have hM : ∀ (s : CC5Side), ∀ j, (pole (kb (cc5DilutionWord x y t c))).n ≤ j →
      (colMask X c s).testBit j = false := by
    intro s j hj
    rw [colMask_spec]
    simp [not_lt.mpr hj]
  have hLa : cutUpTo (pole (kb (cc5DilutionWord x y t c))) (pole (kb (cc5DilutionWord x y t c))).n
      (colMask X c .A) ≤ 4 := by
    unfold locS at hloc
    have : (wdSt X c.val).la = cutUpTo (pole (kb (cc5DilutionWord x y t c)))
        (pole (kb (cc5DilutionWord x y t c))).n (colMask X c .A) := by
      rw [hmk]
      rfl
    omega
  have hLb : cutUpTo (pole (kb (cc5DilutionWord x y t c))) (pole (kb (cc5DilutionWord x y t c))).n
      (colMask X c .B) ≤ 4 := by
    unfold locS at hloc
    have : (wdSt X c.val).lb = cutUpTo (pole (kb (cc5DilutionWord x y t c)))
        (pole (kb (cc5DilutionWord x y t c))).n (colMask X c .B) := by
      rw [hmk]
      rfl
    omega
  have ha := localShores_complete (pole (kb (cc5DilutionWord x y t c))) 4 _
    (hM .A) hLa
  have hb := localShores_complete (pole (kb (cc5DilutionWord x y t c))) 4 _
    (hM .B) hLb
  rw [hmk]
  exact mem_stateList_of_shores _ _ _ ha hb (by rw [← hmk]; exact hloc)

theorem sz_total (X : Finset (CC5DilutionVertex x y t)) :
    ∑ i ∈ Finset.range (cc5DilutionColumnCount x y t), sz (wdSt X i) = X.card := by
  rw [← Fin.sum_univ_eq_sum_range (fun i => sz (wdSt X i)) _]
  calc ∑ c : Fin (cc5DilutionColumnCount x y t), sz (wdSt X (c : Nat))
      = ∑ c : Fin (cc5DilutionColumnCount x y t), ∑ s : CC5Side,
          ∑ u : cc5DilutionLocalVertex (cc5DilutionWord x y t c),
            (if (⟨c, s, u⟩ : CC5DilutionVertex x y t) ∈ X then 1 else 0) :=
        Finset.sum_congr rfl (fun c _ => sz_wdSt X c)
    _ = ∑ v : CC5DilutionVertex x y t, (if v ∈ X then 1 else 0) := by
        rw [sum_vertices (fun v => if v ∈ X then 1 else 0)]
    _ = X.card := by
        rw [card_eq_sum_mem X]

theorem csz_total (X : Finset (CC5DilutionVertex x y t)) :
    ∑ i ∈ Finset.range (cc5DilutionColumnCount x y t), csz (wdSt X i) =
      (Finset.univ \ X).card := by
  have h1 : ∑ i ∈ Finset.range (cc5DilutionColumnCount x y t), (csz (wdSt X i) + sz (wdSt X i)) =
      Fintype.card (CC5DilutionVertex x y t) := by
    rw [card_V_eq_sum, ← Fin.sum_univ_eq_sum_range (fun i => csz (wdSt X i) + sz (wdSt X i)) _]
    apply Finset.sum_congr rfl
    intro c _
    rw [csz_add_sz X c, sum_card_local c]
  rw [Finset.sum_add_distrib, sz_total X] at h1
  rw [Finset.card_univ_sdiff]
  omega


theorem sumW_word_sz (X : Finset (CC5DilutionVertex x y t)) :
    sumW sz ((List.range (cc5DilutionColumnCount x y t)).map (wdSt X)) =
      ∑ i ∈ Finset.range (cc5DilutionColumnCount x y t), sz (wdSt X i) := by
  unfold sumW
  rw [List.map_map]
  exact list_sum_range (fun i => sz (wdSt X i)) _

theorem sumW_word_csz (X : Finset (CC5DilutionVertex x y t)) :
    sumW csz ((List.range (cc5DilutionColumnCount x y t)).map (wdSt X)) =
      ∑ i ∈ Finset.range (cc5DilutionColumnCount x y t), csz (wdSt X i) := by
  unfold sumW
  rw [List.map_map]
  exact list_sum_range (fun i => csz (wdSt X i)) _

end CC5DilutionCutBound

open CC5DilutionCutBound SnarkBounds.CC5DilutionMaskRelate SnarkBounds.CC5MixedAutomaton
  SnarkBounds.CC5MixedCycle SnarkBounds.CC5MixedCyclic

open scoped Classical

open Finset SimpleGraph

/-- Small cuts of the dilution graph: a cut of fewer than five edges has a shore or a
complement of at most two vertices (`hbig` is the paper's `a + b ≥ 8` size assumption). -/
theorem cc5Dilution_smallCut_has_small_shore
    (x y t : Nat) (hx : 0 < x) (ht : 0 < t) (hbig : 8 <= 4 * t * x + 2 * t * y)
    (X : Finset (CC5DilutionVertex x y t))
    (hsmall : (SimpleGraph.edgeBoundary (cc5DilutionGraph x y t) X).card < 5) :
    X.card <= 2 ∨ (Finset.univ \ X).card <= 2 := by
  have hN8 : 8 ≤ cc5DilutionColumnCount x y t := hbig
  have : NeZero (cc5DilutionColumnCount x y t) := ⟨by omega⟩
  have hcyc := cyc_wdSt_eq hx ht X
  have hlen : ((List.range (cc5DilutionColumnCount x y t)).map (wdSt X)).length =
      cc5DilutionColumnCount x y t := by
    simp
  have hcc : cyc cost ((List.range (cc5DilutionColumnCount x y t)).map (wdSt X)) ≤ 4 := by
    rw [hcyc]
    omega
  have hG := mem_word X hcc
  have hlen5 : 5 ≤ ((List.range (cc5DilutionColumnCount x y t)).map (wdSt X)).length := by
    rw [hlen]
    omega
  rcases closed_word_small _ hG hlen5 hcc with ⟨-, h1⟩ | ⟨-, h2⟩
  · left
    rw [sumW_word_sz X, sz_total X] at h1
    exact h1
  · right
    rw [sumW_word_csz X, csz_total X] at h2
    exact h2

end SnarkBounds
