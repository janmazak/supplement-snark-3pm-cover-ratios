module

public import SnarkBounds.CC5DilutionInternalCount
public import SnarkBounds.CC5MixedAutomaton

@[expose] public section


/-!
# Column states of a dilution shore

A shore `X` of the dilution graph determines, for every column `c` and side `s`, a
pole mask `colMask X c s` (bit `j` = the local vertex of index `j` lies in `X`).
The column state `wdSt X c` is the canonical paired state of the two masks. This
module relates its cut charges, rung and lane bits, and popcounts to the graph.
-/

namespace SnarkBounds
namespace CC5DilutionMaskRelate

open Finset SimpleGraph SnarkBounds.CC5MixedPole SnarkBounds.CC5DilutionColumnIndex
  SnarkBounds.CC5DilutionInternalCount SnarkBounds.CC5MixedAutomaton

open scoped Classical

variable {x y t : Nat}

/-- Pole mask of side `s` of column `c` of the shore `X`. -/
noncomputable def colMask (X : Finset (CC5DilutionVertex x y t))
    (c : Fin (cc5DilutionColumnCount x y t)) (s : CC5Side) : Nat :=
  Classical.choose (exists_mask (pole (kb (cc5DilutionWord x y t c))).n (colPred X c s))

theorem colMask_spec (X : Finset (CC5DilutionVertex x y t))
    (c : Fin (cc5DilutionColumnCount x y t)) (s : CC5Side) (j : Nat) :
    (colMask X c s).testBit j =
      decide (j < (pole (kb (cc5DilutionWord x y t c))).n ∧ colPred X c s j) :=
  Classical.choose_spec (exists_mask _ _) j

/-- Column state of index `i` (a fixed default outside the columns). -/
noncomputable def wdSt (X : Finset (CC5DilutionVertex x y t)) (i : Nat) : St :=
  if h : i < cc5DilutionColumnCount x y t then
    mkSt (kb (cc5DilutionWord x y t ⟨i, h⟩)) (colMask X ⟨i, h⟩ .A) (colMask X ⟨i, h⟩ .B)
  else mkSt true 0 0

theorem wdSt_col (X : Finset (CC5DilutionVertex x y t))
    (c : Fin (cc5DilutionColumnCount x y t)) :
    wdSt X c.val = mkSt (kb (cc5DilutionWord x y t c)) (colMask X c .A) (colMask X c .B) := by
  unfold wdSt
  rw [dite_eq_left c.isLt]

theorem bit_term (X : Finset (CC5DilutionVertex x y t))
    (c : Fin (cc5DilutionColumnCount x y t)) (s : CC5Side) (τ : DTerminal) :
    (colMask X c s).testBit (poleTermIdx (kb (cc5DilutionWord x y t c)) τ) =
      decide ((⟨c, s, cc5DilutionTerminal (cc5DilutionWord x y t c) τ⟩ :
        CC5DilutionVertex x y t) ∈ X) := by
  rw [← locIdx_terminal (cc5DilutionWord x y t c) τ]
  exact testBit_locIdx X c s (colMask X c s) (colMask_spec X c s) _

theorem pole_tu_eq (k : CC5DilutionKind) : (pole (kb k)).tu = poleTermIdx (kb k) .u := by
  cases k <;> rfl

theorem pole_tv_eq (k : CC5DilutionKind) : (pole (kb k)).tv = poleTermIdx (kb k) .v := by
  cases k <;> rfl

theorem pole_tw_eq (k : CC5DilutionKind) : (pole (kb k)).tw = poleTermIdx (kb k) .w := by
  cases k <;> rfl

theorem pole_tx_eq (k : CC5DilutionKind) : (pole (kb k)).tx = poleTermIdx (kb k) .x := by
  cases k <;> rfl

theorem pole_ty_eq (k : CC5DilutionKind) : (pole (kb k)).ty = poleTermIdx (kb k) .y := by
  cases k <;> rfl

/-- Bit-level comparison of two Boolean-valued memberships. -/
theorem xor_ite (P Q : Prop) [Decidable P] [Decidable Q] :
    (if P ≠ Q then 1 else 0) = (if (decide P == decide Q) = true then 0 else 1) := by
  by_cases hP : P <;> by_cases hQ : Q <;> simp [hP, hQ]

/-- The rung bit of column `c` is the charge of its state. -/
theorem rung_wdSt (X : Finset (CC5DilutionVertex x y t))
    (c : Fin (cc5DilutionColumnCount x y t)) :
    (if d5cSRungCutP x y t c X then 1 else 0) = rung (wdSt X c.val) := by
  rw [wdSt_col]
  simp only [rung, mkSt, St.pole]
  simp only [pole_tw_eq, bit_term]
  unfold d5cSRungCutP d5cSRungTail d5cSRungHead
  by_cases hA : ((⟨c, .A, cc5DilutionTerminal (cc5DilutionWord x y t c) .w⟩ :
      CC5DilutionVertex x y t) ∈ X) <;>
    by_cases hB : ((⟨c, .B, cc5DilutionTerminal (cc5DilutionWord x y t c) .w⟩ :
      CC5DilutionVertex x y t) ∈ X) <;>
    simp [hA, hB]


/-- The transition cost of consecutive column states is the sum of the four lane cuts. -/
theorem conn_wdSt [NeZero (cc5DilutionColumnCount x y t)]
    (X : Finset (CC5DilutionVertex x y t))
    (c : Fin (cc5DilutionColumnCount x y t)) :
    conn (wdSt X c.val) (wdSt X (cc5DilutionNext x y t c).val) =
      ∑ l : Fin 4, (if d5cSLaneCutP x y t c X l then 1 else 0) := by
  rw [wdSt_col X c, wdSt_col X (cc5DilutionNext x y t c)]
  simp only [conn, mkSt, St.pole, pole_tu_eq, pole_tv_eq, pole_tx_eq, pole_ty_eq, bit_term]
  rw [Fin.sum_univ_four]
  simp only [d5cSLaneCutP, d5cSLaneTail, d5cSLaneHead, d5cSLaneTailSig, d5cSLaneHeadSig]
  split_ifs <;> simp_all

/-- The sum of a function over the two sides. -/
theorem sum_sides (f : CC5Side → Nat) : ∑ s : CC5Side, f s = f .A + f .B := by
  rw [show (Finset.univ : Finset CC5Side) = {CC5Side.A, CC5Side.B} from rfl,
    Finset.sum_pair (by decide)]

/-- Popcount of a mask as a sum of its bits. -/
theorem popc_eq_sum (m n : Nat) :
    popc m n = ∑ i ∈ Finset.range n, (if m.testBit i then 1 else 0) := by
  induction n with
  | zero => simp [popc]
  | succ n ih =>
    rw [Finset.sum_range_succ, ← ih]
    simp only [popc, List.range_succ, List.countP_append, List.countP_cons, List.countP_nil]
    simp

theorem sum_local (k : CC5DilutionKind) (g : Nat → Nat) :
    ∑ u : cc5DilutionLocalVertex k, g (locIdx k u) = ∑ j ∈ Finset.range (kindN k), g j := by
  cases k with
  | active => exact Fin.sum_univ_eq_sum_range (fun j => g j) 25
  | neutral => exact Fin.sum_univ_eq_sum_range (fun j => g j) 7

/-- Local vertices of one side of column `c` in `X`, counted as the popcount of the mask. -/
theorem colSide_sum (X : Finset (CC5DilutionVertex x y t))
    (c : Fin (cc5DilutionColumnCount x y t)) (s : CC5Side) :
    ∑ u : cc5DilutionLocalVertex (cc5DilutionWord x y t c),
        (if (⟨c, s, u⟩ : CC5DilutionVertex x y t) ∈ X then 1 else 0) =
      popc (colMask X c s) (pole (kb (cc5DilutionWord x y t c))).n := by
  rw [popc_eq_sum]
  have h1 : ∑ j ∈ Finset.range (pole (kb (cc5DilutionWord x y t c))).n,
      (if (colMask X c s).testBit j then 1 else 0) =
      ∑ j ∈ Finset.range (kindN (cc5DilutionWord x y t c)),
        (if colPred X c s j then 1 else 0) := by
    rw [← kb_pole_n]
    apply Finset.sum_congr rfl
    intro j hj
    rw [Finset.mem_range] at hj
    rw [colMask_spec]
    by_cases hp : colPred X c s j
    · simp [hj, hp]
    · simp [hp]
  rw [h1, ← sum_local (cc5DilutionWord x y t c) (fun j => if colPred X c s j then 1 else 0)]
  apply Finset.sum_congr rfl
  intro u _
  by_cases h : (⟨c, s, u⟩ : CC5DilutionVertex x y t) ∈ X
  · simp [colPred_locIdx, h]
  · simp [colPred_locIdx, h]


theorem card_local (k : CC5DilutionKind) :
    Fintype.card (cc5DilutionLocalVertex k) = kindN k := by
  cases k with
  | active => exact Fintype.card_fin 25
  | neutral => exact Fintype.card_fin 7

/-- Summation over the vertices of the dilution graph, column by column. -/
theorem sum_vertices (F : CC5DilutionVertex x y t → Nat) :
    ∑ v : CC5DilutionVertex x y t, F v =
      ∑ c : Fin (cc5DilutionColumnCount x y t), ∑ s : CC5Side,
        ∑ u : cc5DilutionLocalVertex (cc5DilutionWord x y t c), F ⟨c, s, u⟩ := by
  have key := Fintype.sum_equiv
    (Equiv.psigmaEquivSigma (fun i : Fin (cc5DilutionColumnCount x y t) =>
      CC5Side × cc5DilutionLocalVertex (cc5DilutionWord x y t i)))
    F (fun w => F ⟨w.1, w.2⟩) (fun _ => rfl)
  rw [key, Fintype.sum_sigma]
  apply Finset.sum_congr rfl
  intro c _
  rw [Fintype.sum_prod_type]

theorem card_eq_sum_mem (X : Finset (CC5DilutionVertex x y t)) :
    X.card = ∑ v : CC5DilutionVertex x y t, (if v ∈ X then 1 else 0) := by
  rw [Finset.sum_boole]
  congr 1
  ext v
  simp

theorem card_V_eq_sum :
    Fintype.card (CC5DilutionVertex x y t) =
      ∑ c : Fin (cc5DilutionColumnCount x y t), ∑ _s : CC5Side,
        ∑ _u : cc5DilutionLocalVertex (cc5DilutionWord x y t c), (1 : Nat) := by
  rw [Fintype.card_eq_sum_ones, sum_vertices]

theorem popc_le (m n : Nat) : popc m n ≤ n := by
  unfold popc
  have := List.countP_le_length (p := fun i => m.testBit i) (l := List.range n)
  simpa using this

theorem sz_wdSt (X : Finset (CC5DilutionVertex x y t))
    (c : Fin (cc5DilutionColumnCount x y t)) :
    sz (wdSt X c.val) = ∑ s : CC5Side, ∑ u : cc5DilutionLocalVertex (cc5DilutionWord x y t c),
      (if (⟨c, s, u⟩ : CC5DilutionVertex x y t) ∈ X then 1 else 0) := by
  rw [sum_sides (fun s => ∑ u : cc5DilutionLocalVertex (cc5DilutionWord x y t c),
    (if (⟨c, s, u⟩ : CC5DilutionVertex x y t) ∈ X then 1 else 0))]
  rw [colSide_sum, colSide_sum]
  rw [wdSt_col]
  simp [sz, mkSt, St.pole]

theorem csz_add_sz (X : Finset (CC5DilutionVertex x y t))
    (c : Fin (cc5DilutionColumnCount x y t)) :
    csz (wdSt X c.val) + sz (wdSt X c.val) = 2 * (pole (kb (cc5DilutionWord x y t c))).n := by
  have h1 := popc_le (colMask X c .A) (pole (kb (cc5DilutionWord x y t c))).n
  have h2 := popc_le (colMask X c .B) (pole (kb (cc5DilutionWord x y t c))).n
  rw [wdSt_col]
  simp only [csz, sz, mkSt, St.pole]
  omega

theorem sum_card_local (c : Fin (cc5DilutionColumnCount x y t)) :
    ∑ _s : CC5Side, ∑ _u : cc5DilutionLocalVertex (cc5DilutionWord x y t c), (1 : Nat) =
      2 * (pole (kb (cc5DilutionWord x y t c))).n := by
  rw [sum_sides (fun _ => ∑ _u : cc5DilutionLocalVertex (cc5DilutionWord x y t c), (1 : Nat))]
  simp only [Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_one, card_local, ← kb_pole_n]
  omega

end CC5DilutionMaskRelate
end SnarkBounds
