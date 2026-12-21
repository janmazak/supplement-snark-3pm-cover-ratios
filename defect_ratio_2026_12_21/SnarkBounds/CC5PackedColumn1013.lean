module

public import SnarkBounds.CC5PackedData

@[expose] public section


namespace SnarkBounds

/-- Column transition reflection for the w-class triple (1, 0, 1), first pool index in `[6, 8)`. -/
theorem packedColumn_101_3 : colBlockRange 1 0 1 6 2 = true := by
  decide +kernel

end SnarkBounds
