module

public import SnarkBounds.CC4SevenQPole.Data

@[expose] public section


/-! Cubic completion of `Q`. -/

namespace SnarkBounds

open SimpleGraph Finset

theorem cc4SevenQ_cubicCompletion : cc4SevenQPole.IsCubicCompletion := by
  unfold FourPole.IsCubicCompletion
  decide +kernel

end SnarkBounds
