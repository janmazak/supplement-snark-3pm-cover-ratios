module

public import SnarkBounds.CC5PackedData

@[expose] public section


namespace SnarkBounds

/-- Internal row-triple reflection for first indices `[12, 15)`. -/
theorem packedInternal_04 : internalBlock 12 3 = true := by
  decide +kernel

end SnarkBounds
