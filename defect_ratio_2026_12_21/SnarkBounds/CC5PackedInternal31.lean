module

public import SnarkBounds.CC5PackedData

@[expose] public section


namespace SnarkBounds

/-- Internal row-triple reflection for first indices `[93, 96)`. -/
theorem packedInternal_31 : internalBlock 93 3 = true := by
  decide +kernel

end SnarkBounds
