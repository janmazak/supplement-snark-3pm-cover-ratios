module

public import SnarkBounds.CC4SevenQPole.Data

@[expose] public section


/-! No triangle of `Q` with first vertex in rows `8 * 2` to `8 * 2 + 7` (kernel check). -/

namespace SnarkBounds.CC4SevenQGirth

theorem cc4SevenQ_no_triangle_rows2 : ∀ a : Fin 32, a.val / 8 = 2 → ∀ b c : Fin 32,
    SnarkBounds.cc4SevenQPole.graph.Adj a b → SnarkBounds.cc4SevenQPole.graph.Adj b c →
    ¬ SnarkBounds.cc4SevenQPole.graph.Adj c a := by
  decide +kernel

end SnarkBounds.CC4SevenQGirth
