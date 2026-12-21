module

public import SnarkBounds.CC5PackedData

@[expose] public section


namespace SnarkBounds

/-- Column transition reflection for the w-class triple (1, 1, 1), first pool index in `[4, 6)`. -/
theorem packedColumn_111_2 : colBlockRange 1 1 1 4 2 = true := by
  decide +kernel

end SnarkBounds
