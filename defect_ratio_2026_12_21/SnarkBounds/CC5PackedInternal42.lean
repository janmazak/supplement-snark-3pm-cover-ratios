module

public import SnarkBounds.CC5PackedData

@[expose] public section


namespace SnarkBounds

/-- Internal row-triple reflection for first indices `[126, 129)`. -/
theorem packedInternal_42 : internalBlock 126 3 = true := by
  decide +kernel

end SnarkBounds
