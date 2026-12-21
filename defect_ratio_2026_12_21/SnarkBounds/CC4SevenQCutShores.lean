module

public import SnarkBounds.CC4SevenQCutBoundary

@[expose] public section


/-!
# The cut conditions of the pole `Q`, checked on the shore list

Every vertex set `X` of `Q` with at most three boundary edges is the shore `shoreSet m` of the
mask `m = maskOf X` listed in `shoreList` with the same cut (`mem_shoreList_of_card_le`).  The
cut-admissibility conditions of `CutAdmissibleFourPole` are therefore finite checks over the 90
listed shores.  The statements below are those checks; each is a kernel computation.

* `shore_two_cut`: a shore with two boundary edges isolates a terminal or splits the terminals
  two and two;
* `shore_three_cut`: a shore with three boundary edges and all terminals on one side isolates
  a nonterminal opposite all terminals;
* `shore_small_cut`: no shore with at most one boundary edge is proper and nonempty.

The terminals of `Q` are `{2, 9, 20, 30}` (`cc4SevenQ_terminals_eq`).
-/

namespace SnarkBounds.CC4SevenQCut

open SimpleGraph Finset SnarkBounds.CC4SevenQShore SnarkBounds.CC4SevenQCut

theorem cc4SevenQ_terminals_eq : cc4SevenQPole.terminals = {2, 9, 20, 30} := by
  decide +kernel

theorem shore_two_cut : ∀ p ∈ shoreList, p.2 = 2 →
    (∃ z ∈ ({2, 9, 20, 30} : Finset (Fin 32)),
        shoreSet p.1 = {z} ∨ Finset.univ \ shoreSet p.1 = {z}) ∨
      (shoreSet p.1 ∩ {2, 9, 20, 30}).card = 2 := by
  decide +kernel

theorem shore_three_cut : ∀ p ∈ shoreList, p.2 = 3 →
    (({2, 9, 20, 30} : Finset (Fin 32)) ⊆ shoreSet p.1 ∨
      ({2, 9, 20, 30} : Finset (Fin 32)) ⊆ Finset.univ \ shoreSet p.1) →
    (({2, 9, 20, 30} : Finset (Fin 32)) ⊆ shoreSet p.1 ∧
        ∃ z : Fin 32, z ∉ ({2, 9, 20, 30} : Finset (Fin 32)) ∧
          Finset.univ \ shoreSet p.1 = {z}) ∨
      (({2, 9, 20, 30} : Finset (Fin 32)) ⊆ Finset.univ \ shoreSet p.1 ∧
        ∃ z : Fin 32, z ∉ ({2, 9, 20, 30} : Finset (Fin 32)) ∧ shoreSet p.1 = {z}) := by
  decide +kernel

theorem shore_small_cut : ∀ p ∈ shoreList, p.2 ≤ 1 → p.1 = 0 ∨ p.1 = 4294967295 := by
  decide +kernel

theorem shoreSet_zero : shoreSet 0 = ∅ := by
  decide +kernel

theorem shoreSet_full : shoreSet 4294967295 = Finset.univ := by
  decide +kernel

end SnarkBounds.CC4SevenQCut
