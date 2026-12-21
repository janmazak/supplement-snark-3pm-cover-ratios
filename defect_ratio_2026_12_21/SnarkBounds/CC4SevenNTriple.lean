module

public import SnarkBounds.CC4SevenNLocal
public import SnarkBounds.CC4SevenQTripleTables

@[expose] public section


/-!
# Triple check of the local potential for the neutral pole `N`

For three local matchings `x, y, z` of `N` (words of `CC4SevenNLocal.nLocal`), with
`μ(v)` the 3-bit mask of the members missing the terminal `v`, the local coverage
`cov = popcount (x ||| y ||| z) + [μ(0) ≠ 0] + [μ(4) ≠ 0]` and the boundary states
`s = 8 μ(2) + μ(3)`, `t = 8 μ(0) + μ(4)` satisfy `cov + h(s) ≤ 12 + h(t)`
(`T_N(s,t) ≤ 12 + h(t) - h(s)` for the local maxima `T_N`).  The check is over the
`11 ^ 3` triples, which the kernel evaluates directly.
-/

namespace SnarkBounds.CC4SevenNTriple

open SnarkBounds SnarkBounds.CC4SevenBits SnarkBounds.CC4SevenQTriple

/-- Positions of the internal edges at a terminal `v` of `N`. -/
def nTermPos (v : Nat) : List Nat := (SnarkBounds.CC4SevenNLocal.nCons.getD v ([], true)).1

/-- The terminal `v` is missed by the matching `x`. -/
def nMissBit (x v : Nat) : Nat := if cntB x (nTermPos v) = 0 then 1 else 0

/-- The 3-bit mask of the members of a triple missing the terminal `v`. -/
def nMu (x y z v : Nat) : Nat := nMissBit x v + 2 * nMissBit y v + 4 * nMissBit z v

/-- The inequality for one triple, as a Boolean. -/
def nOK (x y z : Nat) : Bool :=
  decide (pc48 (x ||| y ||| z) + (if nMu x y z 0 = 0 then 0 else 1) +
      (if nMu x y z 4 = 0 then 0 else 1) + hv (8 * nMu x y z 2 + nMu x y z 3) ≤
    12 + hv (8 * nMu x y z 0 + nMu x y z 4))

/-- The check over all triples of local matchings. -/
theorem nAll : SnarkBounds.CC4SevenNLocal.nLocal.all (fun x =>
    SnarkBounds.CC4SevenNLocal.nLocal.all (fun y =>
      SnarkBounds.CC4SevenNLocal.nLocal.all (fun z => nOK x y z))) = true := by
  decide +kernel

/-- The local potential inequality of `N` for every triple of local matchings. -/
theorem nTriple_bound (x y z : Nat) (hx : x ∈ SnarkBounds.CC4SevenNLocal.nLocal)
    (hy : y ∈ SnarkBounds.CC4SevenNLocal.nLocal) (hz : z ∈ SnarkBounds.CC4SevenNLocal.nLocal) :
    pc48 (x ||| y ||| z) + (if nMu x y z 0 = 0 then 0 else 1) + (if nMu x y z 4 = 0 then 0 else 1)
        + hv (8 * nMu x y z 2 + nMu x y z 3) ≤
      12 + hv (8 * nMu x y z 0 + nMu x y z 4) := by
  have hall := List.all_eq_true.mp nAll x hx
  have hall2 := List.all_eq_true.mp hall y hy
  have hall3 := List.all_eq_true.mp hall2 z hz
  exact of_decide_eq_true hall3

end SnarkBounds.CC4SevenNTriple
