module

public import SnarkBounds.CC4SevenQPole.Data

@[expose] public section


/-! Well-formedness and terminal non-adjacency of `Q`. -/

namespace SnarkBounds

open SimpleGraph Finset

theorem cc4SevenQ_wellFormed : cc4SevenQPole.IsWellFormed := by
  have hl : Function.Injective cc4SevenQPole.left := by
    intro a b h
    fin_cases a <;> fin_cases b <;> first | rfl | exact absurd h (by decide)
  have hr : Function.Injective cc4SevenQPole.right := by
    intro a b h
    fin_cases a <;> fin_cases b <;> first | rfl | exact absurd h (by decide)
  refine ⟨hl, hr, ?_, ?_⟩
  · decide
  · decide +kernel

theorem cc4SevenQ_terminals_nonadjacent :
    ∀ x ∈ cc4SevenQPole.terminals, ∀ y ∈ cc4SevenQPole.terminals,
      x ≠ y → ¬ cc4SevenQPole.graph.Adj x y := by
  decide +kernel

end SnarkBounds
