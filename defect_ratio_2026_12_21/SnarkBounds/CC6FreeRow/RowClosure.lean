module

public import Cubic.Sat.ChunkedLrat
public import SnarkBounds.CC6PairedSymbreak
public import Mathlib.Data.Fintype.Perm

@[expose] public section


/-!
# Colour-permutation closure of the free-dangling-edge row CNFs (generic part)

The row CNFs `SnarkBounds/CC6FreeRow/{TRow,BRow}/Rows.lean` are the plain CNF of one row (no
symmetry break) followed by the two break clauses `CC6PairedSymbreak.symbreakClauses`.
Colour bits of inner item `i` (0-based) are the DIMACS variables `4i+1, 4i+2, 4i+3`, and its
uncharged flag is `4i+4`; the sequential-counter auxiliaries come after `4 * nI`.

This file is data-free. It provides:

* `rowPv nI s`: the variable map of the colour permutation `s` (permutes the colour bits of
  every item, fixes the uncharged flags and the auxiliaries);
* `closedBlk pv B src W`: a Bool check, for one block `src` of a blocked CNF `B`
  (a list of blocks of clauses), that every clause of `src` has a witness pair `(block, offset)`
  naming a clause of `B` that is a permutation of its image under `pv`. The witnesses are data
  (computed by `cc6_row_closure.py`); each block is decided by the kernel in its own declaration,
  so a declaration only reads its block and the blocks it cites;
* `closedBlk_sound`, `closed_of_blocks`: passing block checks give the `hclosed` hypothesis of
  `CC6PairedSymbreak.unsat_free_of_symbreak_unsat` for the flattened CNF;
* `not_sat_of_proof`: a refutation of the DIMACS CNF gives no Bool assignment satisfying the
  CNF in the `CC6PairedSymbreak.Sat` sense.

No `native_decide`, no axioms.
-/

namespace SnarkBounds.CC6FreeRow

open SnarkBounds.CC6PairedSymbreak Cubic.Sat.ChunkedLrat

/-- Variable map of the colour permutation `s` for a CNF with `nI` items: the colour bits
`4i+1..4i+3` of item `i` are moved by `s`; the uncharged flags and auxiliaries are fixed. -/
def rowPv (nI : Nat) (s : Equiv.Perm (Fin 3)) (v : Nat) : Nat :=
  if hv : 1 ≤ v ∧ v ≤ 4 * nI ∧ (v - 1) % 4 < 3 then
    4 * ((v - 1) / 4) + 1 + (s ⟨(v - 1) % 4, hv.2.2⟩).val
  else v

/-- The colour permutation moves the edge-0 colour bits `1, 2, 3` as `s` does. -/
theorem rowPv_edge0 (nI : Nat) (hnI : 1 ≤ nI) (s : Equiv.Perm (Fin 3)) (i : Fin 3) :
    rowPv nI s (i.val + 1) = (s i).val + 1 := by
  have hi := i.isLt
  unfold rowPv
  rw [dite_eq_left ⟨by omega, by omega, by omega⟩]
  have h1 : (i.val + 1 - 1) / 4 = 0 := by omega
  have h2 : (⟨(i.val + 1 - 1) % 4, by omega⟩ : Fin 3) = i := Fin.ext (by simp; omega)
  rw [h1, h2]
  omega

/-- Lookup of clause `j.2` of block `j.1` in the blocked CNF `B`. -/
def blkAt (B : List (List (List Int))) (j : Nat × Nat) : Option (List Int) :=
  match B[j.1]? with
  | some blk => blk[j.2]?
  | none => none

/-- Bool check of the witnesses of one block `src` of the blocked CNF `B`: `W` has one pair
`(block, offset)` per clause of `src`, and each pair names a clause of `B` that is a permutation
of the image of the clause under `pv`. Only `src` and the referenced blocks are read. -/
def closedBlk (pv : Nat → Nat) (B : List (List (List Int))) (src : List (List Int))
    (W : List (Nat × Nat)) : Bool :=
  decide (W.length = src.length) &&
    (src.zip W).all fun p =>
      match blkAt B p.2 with
      | some T => T.isPerm (p.1.map (permLit pv))
      | none => false

theorem blkAt_mem {B : List (List (List Int))} {j : Nat × Nat} {T : List Int}
    (h : blkAt B j = some T) : T ∈ B.flatten := by
  unfold blkAt at h
  split at h
  · rename_i blk hblk
    exact List.mem_flatten.mpr ⟨blk, List.mem_of_getElem? hblk, List.mem_of_getElem? h⟩
  · cases h

/-- A passing block check gives the closure property for the clauses of the block. -/
theorem closedBlk_sound {pv : Nat → Nat} {B : List (List (List Int))} {src : List (List Int)}
    {W : List (Nat × Nat)} (h : closedBlk pv B src W = true) :
    ∀ C ∈ src, ∃ C' ∈ B.flatten, C'.Perm (C.map (permLit pv)) := by
  intro C hC
  unfold closedBlk at h
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
  obtain ⟨hlen, hall⟩ := h
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hC
  have hWi : i < (src.zip W).length := by simp; omega
  have hmem := hall _ (List.getElem_mem hWi)
  rw [List.getElem_zip] at hmem
  simp only at hmem
  split at hmem
  · rename_i T hT
    refine ⟨T, blkAt_mem hT, ?_⟩
    rw [← List.isPerm_iff]
    exact hmem
  · simp at hmem

/-- Closure of the whole blocked CNF from closure of each block. -/
theorem closed_of_blocks {pv : Nat → Nat} {B : List (List (List Int))}
    (hB : ∀ blk ∈ B, ∃ W, closedBlk pv B blk W = true) :
    ∀ C ∈ B.flatten, ∃ C' ∈ B.flatten, C'.Perm (C.map (permLit pv)) := by
  intro C hC
  obtain ⟨blk, hblk, hCblk⟩ := List.mem_flatten.mp hC
  obtain ⟨W, hW⟩ := hB blk hblk
  exact closedBlk_sound hW C hCblk

/-- The six colour permutations of `Fin 3`, as the values used by the row certificates. -/
def g0 : Equiv.Perm (Fin 3) := Equiv.refl _
def g1 : Equiv.Perm (Fin 3) := Equiv.swap 0 1
def g2 : Equiv.Perm (Fin 3) := Equiv.swap 0 2
def g3 : Equiv.Perm (Fin 3) := Equiv.swap 1 2
def g4 : Equiv.Perm (Fin 3) := (Equiv.swap 0 1).trans (Equiv.swap 1 2)
def g5 : Equiv.Perm (Fin 3) := (Equiv.swap 1 2).trans (Equiv.swap 0 1)

/-- Every permutation of `Fin 3` is one of `g0 .. g5`. -/
theorem perm3_cases (s : Equiv.Perm (Fin 3)) :
    s = g0 ∨ s = g1 ∨ s = g2 ∨ s = g3 ∨ s = g4 ∨ s = g5 := by
  revert s
  decide

/-- A refutation of the DIMACS CNF `rows` (as a Mathlib formula) gives no Bool assignment
satisfying `rows` in the `CC6PairedSymbreak.Sat` sense. -/
theorem not_sat_of_proof {T : _root_.Sat.Fmla} {rows : List (List Int)}
    (hT : T = dimacsFmla rows) (hp : T.proof _root_.Sat.Clause.nil) :
    ¬ ∃ b : Nat → Bool, Sat rows b := by
  rintro ⟨b, hb⟩
  refine not_dimacs_rows_of_proof rows T hT hp (fun i => b (i + 1) = true) ?_
  intro row hrow
  unfold DimacsRowSat
  obtain ⟨l, hl, hC⟩ := hb row hrow
  rcases hC with ⟨hpos, hval⟩ | ⟨hneg, hval⟩
  · refine ⟨l, hl, ?_⟩
    unfold _root_.Sat.Literal.ofInt
    rw [ite_eq_right (by omega)]
    show ¬ ¬ (b ((l - 1).toNat + 1) = true)
    rw [show (l - 1).toNat + 1 = l.toNat by omega, hval]
    simp
  · refine ⟨l, hl, ?_⟩
    unfold _root_.Sat.Literal.ofInt
    rw [ite_eq_left hneg]
    show ¬ (b ((-l - 1).toNat + 1) = true)
    rw [show (-l - 1).toNat + 1 = (-l).toNat by omega, hval]
    simp

end SnarkBounds.CC6FreeRow
