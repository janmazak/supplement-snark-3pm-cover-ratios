module

public import SnarkBounds.CC5PackedData

@[expose] public section


namespace SnarkBounds

/-- Internal row-triple reflection for first indices `[135, 138)`. -/
theorem packedInternal_45 : internalBlock 135 3 = true := by
  decide +kernel

end SnarkBounds
