module

public import SnarkBounds.CC5PackedData

@[expose] public section


namespace SnarkBounds

/-- Column transition reflection for the w-class triple (1, 0, 0), first pool index in `[6, 8)`. -/
theorem packedColumn_100_3 : colBlockRange 1 0 0 6 2 = true := by
  decide +kernel

end SnarkBounds
