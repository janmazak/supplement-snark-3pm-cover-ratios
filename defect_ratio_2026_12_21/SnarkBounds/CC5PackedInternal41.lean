module

public import SnarkBounds.CC5PackedData

@[expose] public section


namespace SnarkBounds

/-- Internal row-triple reflection for first indices `[123, 126)`. -/
theorem packedInternal_41 : internalBlock 123 3 = true := by
  decide +kernel

end SnarkBounds
