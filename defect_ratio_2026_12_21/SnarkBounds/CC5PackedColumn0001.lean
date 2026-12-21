module

public import SnarkBounds.CC5PackedData

@[expose] public section


namespace SnarkBounds

/-- Column transition reflection for the w-class triple (0, 0, 0), first pool index in `[2, 4)`. -/
theorem packedColumn_000_1 : colBlockRange 0 0 0 2 2 = true := by
  decide +kernel

end SnarkBounds
