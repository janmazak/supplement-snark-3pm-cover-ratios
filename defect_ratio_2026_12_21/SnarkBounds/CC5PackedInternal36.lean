module

public import SnarkBounds.CC5PackedData

@[expose] public section


namespace SnarkBounds

/-- Internal row-triple reflection for first indices `[108, 111)`. -/
theorem packedInternal_36 : internalBlock 108 3 = true := by
  decide +kernel

end SnarkBounds
