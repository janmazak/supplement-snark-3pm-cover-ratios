module

public import SnarkBounds.CC5PackedData

@[expose] public section


namespace SnarkBounds

/-- Internal row-triple reflection for first indices `[129, 132)`. -/
theorem packedInternal_43 : internalBlock 129 3 = true := by
  decide +kernel

end SnarkBounds
