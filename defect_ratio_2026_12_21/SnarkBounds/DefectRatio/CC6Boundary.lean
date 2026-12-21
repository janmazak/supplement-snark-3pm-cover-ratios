module

public import SnarkBounds.DefectRatio.CC6Word
public import SnarkBounds.SmallCuts.Model

@[expose] public section

open Finset SimpleGraph

namespace SnarkBounds.DefectRatio

/-- Pull back an ambient shore to the pole at position `i`. -/
def cc6BlockPart {k : Nat} (W : Fin k → CC6Letter) (i : Fin k)
    (S : Finset (CC6WordVertex W)) : Finset (Fin (cc6PoleSize (W i))) :=
  Finset.univ.filter fun v => (⟨i, v⟩ : CC6WordVertex W) ∈ S

theorem cc6BlockPart_mem {k : Nat} (W : Fin k → CC6Letter) (i : Fin k)
    (S : Finset (CC6WordVertex W)) (v : Fin (cc6PoleSize (W i))) :
    v ∈ cc6BlockPart W i S ↔ (⟨i, v⟩ : CC6WordVertex W) ∈ S := by
  simp [cc6BlockPart]

/-- The pole pullbacks partition every shore of the circular word graph. -/
theorem cc6BlockPart_card_sum {k : Nat} (W : Fin k → CC6Letter)
    (S : Finset (CC6WordVertex W)) :
    (∑ i : Fin k, (cc6BlockPart W i S).card) = S.card := by
  classical
  let e : (Σ i : Fin k, {v : Fin (cc6PoleSize (W i)) // v ∈ cc6BlockPart W i S}) ≃
      {x : CC6WordVertex W // x ∈ S} := {
    toFun x := ⟨⟨x.1, x.2.1⟩, (cc6BlockPart_mem W x.1 S x.2.1).mp x.2.2⟩
    invFun x := ⟨x.1.1, ⟨x.1.2, (cc6BlockPart_mem W x.1.1 S x.1.2).mpr x.2⟩⟩
    left_inv x := by cases x; rfl
    right_inv x := by cases x; rfl }
  have hcard := Fintype.card_congr e
  rw [Fintype.card_sigma] at hcard
  simpa only [Fintype.card_coe] using hcard

/-- The contribution of a single circular junction to a cut. -/
def cc6JunctionCutBit {k : Nat} [NeZero k] (W : Fin k → CC6Letter)
    (S : Finset (CC6WordVertex W)) (i : Fin k) (lane : Fin 3) : Bool :=
  decide ((⟨i, cc6Right (W i) lane⟩ : CC6WordVertex W) ∈ S) !=
    decide ((⟨i + 1, cc6Left (W (i + 1)) lane⟩ : CC6WordVertex W) ∈ S)

@[simp] theorem cc6JunctionCutBit_eq_true_iff {k : Nat} [NeZero k] (W : Fin k → CC6Letter)
    (S : Finset (CC6WordVertex W)) (i : Fin k) (lane : Fin 3) :
    cc6JunctionCutBit W S i lane = true ↔
      ((⟨i, cc6Right (W i) lane⟩ : CC6WordVertex W) ∈ S) !=
        ((⟨i + 1, cc6Left (W (i + 1)) lane⟩ : CC6WordVertex W) ∈ S) := by
  by_cases hr : (⟨i, cc6Right (W i) lane⟩ : CC6WordVertex W) ∈ S <;>
    by_cases hl : (⟨i + 1, cc6Left (W (i + 1)) lane⟩ : CC6WordVertex W) ∈ S <;>
    simp [cc6JunctionCutBit, hr, hl]

/-!
Boundary-transfer target (not yet proved):

For every nonempty word (`[NeZero k]`), the edge boundary of `S` in
`cc6WordGraph W` is the disjoint union of the images of
`(cc6PoleGraph (W i)).edgeBoundary (cc6BlockPart W i S)` and the junction edges
whose `cc6JunctionCutBit W S i lane` is true. Consequently,

```
(SimpleGraph.edgeBoundary (cc6WordGraph W) S).card =
  (∑ i : Fin k,
    (SimpleGraph.edgeBoundary (cc6PoleGraph (W i)) (cc6BlockPart W i S)).card) +
  (∑ i : Fin k, ∑ lane : Fin 3,
    if cc6JunctionCutBit W S i lane then 1 else 0)
```

The proof should reuse `cc6WordGraph_adj_iff`: its internal relation identifies
the within-pole terms, and its junction relation identifies the XOR terms. The
remaining obligations are injectivity/disjointness of these edge families.
Junction indexing is by `(i, lane)`, so the wraparound seam is counted once for
each `i`; the internal/junction disjointness argument also covers `k = 1`, where
a seam joins two terminals of the same pole.

Specializations to prove from the generic identity:

* For a shore contained in a one-pole strip in a word of length at least three,
  the boundary count is the pole boundary plus the three left and three right
  terminal membership bits.
* For a shore contained in a two-pole strip, the count is the two pole
  boundaries, the outer left and right terminal counts, and the three XORs at
  the middle seam.
* For a closure of length one, the count is the pole boundary plus the three
  XORs between its right and left terminals.
* For a closure of length two, the count is both pole boundaries plus the XORs
  at both seams, including the wraparound seam.

`cc6BlockPart_card_sum` is already proved above and supplies the shore-size
transfer. Strip wrappers should additionally use `stripBoundary_eq` under its
containment hypothesis. The fixed formulas and names are recorded in `cc6.md`.
-/

end SnarkBounds.DefectRatio
