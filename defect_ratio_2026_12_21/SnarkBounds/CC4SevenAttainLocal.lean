module

public import SnarkBounds.CC4SevenEighths
public import SnarkBounds.CC4SevenQLocal
public import SnarkBounds.CC4SevenNLocal

@[expose] public section


/-!
# Attaining local triples at boundary state `9`

Witnesses for `CC4SevenOpenAttained` (paper `thm:cc4-transfer`, state `9 = 8*1+1`).
At state `9` every terminal of the pole is missed by member `0` and covered by members
`1` and `2`.  The local triples are:

* `Q`: the words `3438435930452` (member 0), `40710519997578` (member 1) and
  `38040578566689` (member 2) of `CC4SevenQLocal.qLocal`, with
  `pc48(x|y|z) = 40`; the local coverage is `40 + 2 = 42`.
* `N`: the words `520`, `326`, `177` of `CC4SevenNLocal.nLocal`, with
  union `10`; the local coverage is `10 + 2 = 12`.

The edge sets below are the decoded bit words (bit `i` of a word selects the
`i`-th edge of `qEdges` / `nEdges`).  The Lean facts about them are checked
directly on the explicit sets; the words are shown to be local matchings.
-/

namespace SnarkBounds.CC4SevenAttainLocal

open SimpleGraph Finset

/-- Member `0` of the `Q` triple: its 14 internal edges cover the 28 nonterminals
and miss the terminals `2, 9, 20, 30`. -/
def qAttain0 : Finset (Sym2 (Fin 32)) :=
  ([s(0, 14), s(3, 15), s(10, 11), s(12, 13), s(16, 17), s(4, 5), s(24, 25), s(7, 28), s(1, 18), s(19, 21), s(22, 23), s(6, 8), s(29, 31), s(26, 27)] : List (Sym2 (Fin 32))).toFinset

/-- Member `1` of the `Q` triple (covers all 32 vertices). -/
def qAttain1 : Finset (Sym2 (Fin 32)) :=
  ([s(0, 10), s(3, 13), s(12, 14), s(15, 17), s(2, 4), s(5, 16), s(11, 21), s(7, 24), s(1, 20), s(18, 19), s(22, 23), s(8, 25), s(26, 28), s(29, 31), s(9, 27), s(6, 30)] : List (Sym2 (Fin 32))).toFinset

/-- Member `2` of the `Q` triple (covers all 32 vertices). -/
def qAttain2 : Finset (Sym2 (Fin 32)) :=
  ([s(0, 3), s(4, 10), s(14, 17), s(13, 16), s(7, 15), s(11, 21), s(12, 25), s(2, 24), s(5, 22), s(1, 18), s(20, 23), s(28, 31), s(9, 19), s(8, 29), s(26, 27), s(6, 30)] : List (Sym2 (Fin 32))).toFinset

/-- Member `0` of the `N` triple (misses the terminals `0, 2, 3, 4`). -/
def nAttain0 : Finset (Sym2 (Fin 8)) :=
  ([s(1, 6), s(5, 7)] : List (Sym2 (Fin 8))).toFinset

/-- Member `1` of the `N` triple (covers all 8 vertices). -/
def nAttain1 : Finset (Sym2 (Fin 8)) :=
  ([s(0, 5), s(1, 2), s(3, 6), s(4, 7)] : List (Sym2 (Fin 8))).toFinset

/-- Member `2` of the `N` triple (covers all 8 vertices). -/
def nAttain2 : Finset (Sym2 (Fin 8)) :=
  ([s(0, 1), s(2, 7), s(3, 5), s(4, 6)] : List (Sym2 (Fin 8))).toFinset


/-- The three members of the `Q` triple, indexed by `Fin 3`. -/
def qAttain : Fin 3 → Finset (Sym2 (Fin 32)) := ![qAttain0, qAttain1, qAttain2]

/-- The three members of the `N` triple, indexed by `Fin 3`. -/
def nAttain : Fin 3 → Finset (Sym2 (Fin 8)) := ![nAttain0, nAttain1, nAttain2]

/-! ## Membership in the local lists -/

theorem qAttain_words_mem :
    3438435930452 ∈ SnarkBounds.CC4SevenQLocal.qLocal ∧
      40710519997578 ∈ SnarkBounds.CC4SevenQLocal.qLocal ∧
      38040578566689 ∈ SnarkBounds.CC4SevenQLocal.qLocal := by
  decide +kernel

theorem nAttain_words_mem :
    520 ∈ SnarkBounds.CC4SevenNLocal.nLocal ∧
      326 ∈ SnarkBounds.CC4SevenNLocal.nLocal ∧
      177 ∈ SnarkBounds.CC4SevenNLocal.nLocal := by
  decide +kernel

/-! ## Facts about the explicit sets -/

theorem qAttain_sub (k : Fin 3) : qAttain k ⊆ SnarkBounds.cc4SevenQEdges := by
  fin_cases k <;> decide +kernel

theorem nAttain_sub (k : Fin 3) : nAttain k ⊆ SnarkBounds.cc4NEdges := by
  fin_cases k <;> decide +kernel

/-- Vertex degrees of the `Q` triple: the internal count at `z` plus, for member `0`, the
number of junction edges at `z` (lanes `right l = z` and `left l = z`) is exactly one. -/
theorem qAttain_deg (k : Fin 3) (z : Fin 32) :
    ((qAttain k).filter (fun e => z ∈ e)).card +
      (if k = 0 then ((Finset.univ : Finset (Fin 2)).filter
          (fun l => SnarkBounds.cc4SevenQPole.right l = z)).card +
        ((Finset.univ : Finset (Fin 2)).filter
          (fun l => SnarkBounds.cc4SevenQPole.left l = z)).card else 0) = 1 := by
  fin_cases k <;> revert z <;> decide +kernel

theorem nAttain_deg (k : Fin 3) (z : Fin 8) :
    ((nAttain k).filter (fun e => z ∈ e)).card +
      (if k = 0 then ((Finset.univ : Finset (Fin 2)).filter
          (fun l => SnarkBounds.cc4NPole.right l = z)).card +
        ((Finset.univ : Finset (Fin 2)).filter
          (fun l => SnarkBounds.cc4NPole.left l = z)).card else 0) = 1 := by
  fin_cases k <;> revert z <;> decide +kernel

theorem qAttain_cover : (qAttain 0 ∪ qAttain 1 ∪ qAttain 2).card = 40 := by
  decide +kernel

theorem nAttain_cover : (nAttain 0 ∪ nAttain 1 ∪ nAttain 2).card = 10 := by
  decide +kernel

end SnarkBounds.CC4SevenAttainLocal
