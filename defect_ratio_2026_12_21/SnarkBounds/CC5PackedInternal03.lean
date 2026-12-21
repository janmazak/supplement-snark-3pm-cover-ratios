module

public import SnarkBounds.CC5PackedData

@[expose] public section


namespace SnarkBounds

/-- Internal row-triple reflection for first indices `[9, 12)`. -/
theorem packedInternal_03 : internalBlock 9 3 = true := by
  decide +kernel

end SnarkBounds
