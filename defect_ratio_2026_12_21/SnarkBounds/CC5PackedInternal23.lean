module

public import SnarkBounds.CC5PackedData

@[expose] public section


namespace SnarkBounds

/-- Internal row-triple reflection for first indices `[69, 72)`. -/
theorem packedInternal_23 : internalBlock 69 3 = true := by
  decide +kernel

end SnarkBounds
