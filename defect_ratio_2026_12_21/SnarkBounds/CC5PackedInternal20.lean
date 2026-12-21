module

public import SnarkBounds.CC5PackedData

@[expose] public section


namespace SnarkBounds

/-- Internal row-triple reflection for first indices `[60, 63)`. -/
theorem packedInternal_20 : internalBlock 60 3 = true := by
  decide +kernel

end SnarkBounds
