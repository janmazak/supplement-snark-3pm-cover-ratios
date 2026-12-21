module

public import SnarkBounds.CC4SevenQPole.Data

@[expose] public section


/-! No closed four-walk of `Q` starting in rows `8 * 2` to `8 * 2 + 7` (kernel check). -/

namespace SnarkBounds.CC4SevenQGirth

theorem cc4SevenQ_no_four_rows2 : ∀ a : Fin 32, a.val / 8 = 2 → ∀ b : Fin 32,
    SnarkBounds.cc4SevenQPole.graph.Adj a b → ∀ c : Fin 32,
    SnarkBounds.cc4SevenQPole.graph.Adj b c → ∀ d : Fin 32,
    SnarkBounds.cc4SevenQPole.graph.Adj c d →
    SnarkBounds.cc4SevenQPole.graph.Adj d a → a = c ∨ b = d := by
  decide +kernel

end SnarkBounds.CC4SevenQGirth
