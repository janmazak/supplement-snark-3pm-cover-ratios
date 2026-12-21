module

public import SnarkBounds.CC5PackedData

@[expose] public section


namespace SnarkBounds

/-- Internal row-triple reflection for first indices `[42, 45)`. -/
theorem packedInternal_14 : internalBlock 42 3 = true := by
  decide +kernel

end SnarkBounds
