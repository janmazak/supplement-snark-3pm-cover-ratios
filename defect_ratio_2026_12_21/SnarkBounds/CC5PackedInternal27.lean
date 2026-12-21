module

public import SnarkBounds.CC5PackedData

@[expose] public section


namespace SnarkBounds

/-- Internal row-triple reflection for first indices `[81, 84)`. -/
theorem packedInternal_27 : internalBlock 81 3 = true := by
  decide +kernel

end SnarkBounds
