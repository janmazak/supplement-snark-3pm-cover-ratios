module

public import SnarkBounds.DefectRatio.CC6GirthTwo
public import SnarkBounds.DefectRatio.CC6GirthOneWitness

/-!
# Girth of the cyclic-connectivity-6 compositions

`lem:cc6cyclic` of `defect_ratio.tex` (girth part): for every nonempty word `W`, the graph
`cc6WordGraph W` has girth exactly `6`, and every cyclic shore has at least `6` vertices.
-/

@[expose] public section

namespace SnarkBounds.DefectRatio

open SimpleGraph

/-- `G(W)` has extended girth exactly `6` for every nonempty word. -/
theorem cc6_egirth_eq_six {k : Nat} [NeZero k] (W : Fin k → CC6Letter) :
    (cc6WordGraph W).egirth = 6 :=
  cc6_egirth_eq_six_of W fun hk _ p hp => cc6_cycle_length_ge_six_of_two_le W hk p hp

/-- `G(W)` has girth exactly `6` for every nonempty word. -/
theorem cc6_girth_eq_six {k : Nat} [NeZero k] (W : Fin k → CC6Letter) :
    (cc6WordGraph W).girth = 6 := by
  simp [SimpleGraph.girth, cc6_egirth_eq_six W]

/-- Every cyclic shore of `G(W)` has at least `6` vertices. -/
theorem cc6_card_ge_six_of_cyclicShore' {k : Nat} [NeZero k] (W : Fin k → CC6Letter)
    {S : Finset (CC6WordVertex W)} (hS : cyclicShore (cc6WordGraph W) S) : 6 ≤ S.card :=
  cc6_card_ge_six_of_cyclicShore W (cc6_egirth_eq_six W) hS

end SnarkBounds.DefectRatio
