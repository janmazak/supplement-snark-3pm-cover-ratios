module

public import SnarkBounds.CC5PackedData

@[expose] public section


namespace SnarkBounds

/-- Internal row-triple reflection for first indices `[96, 99)`. -/
theorem packedInternal_32 : internalBlock 96 3 = true := by
  decide +kernel

end SnarkBounds
