module

public import SnarkBounds.CC5PackedData

@[expose] public section


namespace SnarkBounds

/-- Internal row-triple reflection for first indices `[36, 39)`. -/
theorem packedInternal_12 : internalBlock 36 3 = true := by
  decide +kernel

end SnarkBounds
