module

public import SnarkBounds.CC5PackedData

@[expose] public section


namespace SnarkBounds

/-- Internal row-triple reflection for first indices `[21, 24)`. -/
theorem packedInternal_07 : internalBlock 21 3 = true := by
  decide +kernel

end SnarkBounds
