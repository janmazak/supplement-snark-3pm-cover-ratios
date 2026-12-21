module

public import SnarkBounds.CC5PackedData

@[expose] public section


namespace SnarkBounds

/-- Internal row-triple reflection for first indices `[33, 36)`. -/
theorem packedInternal_11 : internalBlock 33 3 = true := by
  decide +kernel

end SnarkBounds
