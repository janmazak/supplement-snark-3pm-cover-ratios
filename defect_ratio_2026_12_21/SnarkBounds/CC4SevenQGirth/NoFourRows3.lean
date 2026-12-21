module

public import SnarkBounds.CC4SevenQPole.Data

@[expose] public section


/-! No closed four-walk of `Q` starting in rows `8 * 3` to `8 * 3 + 7` (kernel check). -/

namespace SnarkBounds.CC4SevenQGirth

theorem cc4SevenQ_no_four_rows3 : ∀ a : Fin 32, a.val / 8 = 3 → ∀ b : Fin 32,
    SnarkBounds.cc4SevenQPole.graph.Adj a b → ∀ c : Fin 32,
    SnarkBounds.cc4SevenQPole.graph.Adj b c → ∀ d : Fin 32,
    SnarkBounds.cc4SevenQPole.graph.Adj c d →
    SnarkBounds.cc4SevenQPole.graph.Adj d a → a = c ∨ b = d := by
  decide +kernel

end SnarkBounds.CC4SevenQGirth
