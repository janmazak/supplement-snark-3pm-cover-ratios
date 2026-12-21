module

public import SnarkBounds.CC5PackedData

@[expose] public section


namespace SnarkBounds

/-- Internal row-triple reflection for first indices `[24, 27)`. -/
theorem packedInternal_08 : internalBlock 24 3 = true := by
  decide +kernel

end SnarkBounds
