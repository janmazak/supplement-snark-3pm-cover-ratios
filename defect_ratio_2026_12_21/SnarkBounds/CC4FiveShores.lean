module

public import SnarkBounds.CC4UniformGain

@[expose] public section

namespace SnarkBounds

open Finset SimpleGraph

theorem cc4_disjoint_five_shores {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (hd : ∀ v, H.degree v = 2)
    (X Y : Finset V) (hx : X.card = 5) (hy : Y.card ≤ 5)
    (bx : edgeBoundary H X = ∅) (by' : edgeBoundary H Y = ∅)
    (hne : X ≠ Y) : Disjoint X Y := by
  classical
  have closed (Z : Finset V) (bZ : edgeBoundary H Z = ∅) {v w : V}
      (hv : v ∈ Z) (hadj : H.Adj v w) : w ∈ Z := by
    by_contra hw
    have hedge : s(v, w) ∈ edgeBoundary H Z := by
      rw [edgeBoundary, mem_filter]
      exact ⟨mem_edgeFinset.mpr hadj, v, hv, w, hw, rfl⟩
    rw [bZ] at hedge
    simp at hedge
  rw [Finset.disjoint_left]
  intro v hvX hvY
  have hXsubset : X ⊆ Y := by
    by_contra hnot
    obtain ⟨w, hwX, hwY⟩ := not_subset.mp hnot
    have hinter : X ∩ Y ⊆ X := inter_subset_left
    have hdiff : X \ Y ⊆ X := sdiff_subset
    have hthree (Z : Finset V) (hz : ∀ u ∈ Z, H.neighborFinset u ⊆ Z)
        (u : V) (hu : u ∈ Z) : 3 ≤ Z.card := by
      have hn : u ∉ H.neighborFinset u := by simp [mem_neighborFinset]
      have hsub : insert u (H.neighborFinset u) ⊆ Z := by
        intro a ha
        rcases mem_insert.mp ha with rfl | ha
        · exact hu
        · exact hz u hu ha
      have hcard : (insert u (H.neighborFinset u)).card = 3 := by
        rw [card_insert_of_notMem hn, card_neighborFinset_eq_degree, hd]
      have hle := card_le_card hsub
      omega
    have hcloseI : ∀ u ∈ X ∩ Y, H.neighborFinset u ⊆ X ∩ Y := by
      intro u hu a ha
      have hu' := mem_inter.mp hu
      have haa : H.Adj u a := (H.mem_neighborFinset u a).mp ha
      exact mem_inter.mpr ⟨closed X bx hu'.1 haa, closed Y by' hu'.2 haa⟩
    have hcloseD : ∀ u ∈ X \ Y, H.neighborFinset u ⊆ X \ Y := by
      intro u hu a ha
      have hu' := mem_sdiff.mp hu
      have haa : H.Adj u a := (H.mem_neighborFinset u a).mp ha
      have haX := closed X bx hu'.1 haa
      have haY : a ∉ Y := by
        intro hyA
        exact hu'.2 (closed Y by' hyA (H.adj_symm haa))
      exact mem_sdiff.mpr ⟨haX, haY⟩
    have hi := hthree (X ∩ Y) hcloseI v (mem_inter.mpr ⟨hvX,hvY⟩)
    have hdif := hthree (X \ Y) hcloseD w (mem_sdiff.mpr ⟨hwX,hwY⟩)
    have hsplit := card_sdiff_add_card_inter X Y
    omega
  have hEq : X = Y := eq_of_subset_of_card_le hXsubset (by omega)
  exact hne hEq

end SnarkBounds
