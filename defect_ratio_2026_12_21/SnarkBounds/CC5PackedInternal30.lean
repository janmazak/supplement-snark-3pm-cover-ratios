module

public import SnarkBounds.CC5PackedData

@[expose] public section


namespace SnarkBounds

/-- Internal row-triple reflection for first indices `[90, 93)`. -/
theorem packedInternal_30 : internalBlock 90 3 = true := by
  decide +kernel

end SnarkBounds
