module

public import SnarkBounds.CC5PackedData

@[expose] public section


namespace SnarkBounds

/-- Internal row-triple reflection for first indices `[120, 123)`. -/
theorem packedInternal_40 : internalBlock 120 3 = true := by
  decide +kernel

end SnarkBounds
