module

public import SnarkBounds.CC4PaperCost
public import SnarkBounds.CC4PaperCostRows0
public import SnarkBounds.CC4PaperCostRows1
public import SnarkBounds.CC4PaperCostRows2
public import SnarkBounds.CC4PaperCostRows3

@[expose] public section

namespace SnarkBounds.CC4PaperCost

private theorem allRows (i : Nat) (hi : i < 208) : checkRow i = true := by
  by_cases h₀ : i < 20
  · exact paperCostRows0 i h₀
  by_cases h₁ : i < 44
  · exact paperCostRows1 i (by omega) h₁
  by_cases h₂ : i < 80
  · exact paperCostRows2 i (by omega) h₂
  exact paperCostRows3 i (by omega) hi

/-- `lem:cc4cost` of the paper. The bound applies to every triple of perfect
matchings of Q, and the two labellings use the same singleton on every dangling edge. -/
theorem cc4_cost_and_attainment :
    (∀ a b c : Finset (EdgeIndex .Q), IsPerfectMatching .Q a → IsPerfectMatching .Q b →
      IsPerfectMatching .Q c → 6 ≤ excess .Q a b c) ∧
    HasAttainingLabelling .Q 6 ∧ HasAttainingLabelling .N 0 :=
  cc4_cost_and_attainment_of_rows allRows

end SnarkBounds.CC4PaperCost
