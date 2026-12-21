module

public import SnarkBounds.CC4SevenQPole.Data

@[expose] public section


/-! No triangle of `Q` with first vertex in rows `8 * 3` to `8 * 3 + 7` (kernel check). -/

namespace SnarkBounds.CC4SevenQGirth

theorem cc4SevenQ_no_triangle_rows3 : ∀ a : Fin 32, a.val / 8 = 3 → ∀ b c : Fin 32,
    SnarkBounds.cc4SevenQPole.graph.Adj a b → SnarkBounds.cc4SevenQPole.graph.Adj b c →
    ¬ SnarkBounds.cc4SevenQPole.graph.Adj c a := by
  decide +kernel

end SnarkBounds.CC4SevenQGirth
