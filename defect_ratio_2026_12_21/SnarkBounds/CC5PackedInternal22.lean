module

public import SnarkBounds.CC5PackedData

@[expose] public section


namespace SnarkBounds

/-- Internal row-triple reflection for first indices `[66, 69)`. -/
theorem packedInternal_22 : internalBlock 66 3 = true := by
  decide +kernel

end SnarkBounds
