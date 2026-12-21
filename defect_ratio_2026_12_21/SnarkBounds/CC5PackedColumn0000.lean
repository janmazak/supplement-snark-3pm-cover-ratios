module

public import SnarkBounds.CC5PackedData

@[expose] public section


namespace SnarkBounds

/-- Column transition reflection for the w-class triple (0, 0, 0), first pool index in `[0, 2)`. -/
theorem packedColumn_000_0 : colBlockRange 0 0 0 0 2 = true := by
  decide +kernel

end SnarkBounds
