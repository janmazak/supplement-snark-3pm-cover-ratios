module

public import SnarkBounds.CC5PackedData

@[expose] public section


namespace SnarkBounds

/-- Internal row-triple reflection for first indices `[6, 9)`. -/
theorem packedInternal_02 : internalBlock 6 3 = true := by
  decide +kernel

end SnarkBounds
