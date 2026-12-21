module

public import SnarkBounds.CC5PackedData

@[expose] public section


namespace SnarkBounds

/-- Internal row-triple reflection for first indices `[63, 66)`. -/
theorem packedInternal_21 : internalBlock 63 3 = true := by
  decide +kernel

end SnarkBounds
