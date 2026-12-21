module

public import SnarkBounds.CC5PackedData

@[expose] public section


namespace SnarkBounds

/-- Internal row-triple reflection for first indices `[3, 6)`. -/
theorem packedInternal_01 : internalBlock 3 3 = true := by
  decide +kernel

end SnarkBounds
