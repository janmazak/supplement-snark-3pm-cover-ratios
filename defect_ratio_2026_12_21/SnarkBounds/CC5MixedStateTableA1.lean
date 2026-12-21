module

public import SnarkBounds.CC5MixedColumn
public import SnarkBounds.CC5MixedShores

@[expose] public section


namespace SnarkBounds
namespace CC5MixedAutomaton

open SnarkBounds.CC5MixedPole

/-- State segment `1` of the column table: the states whose first mask is a
leaf of active chunk `1`. Generated; the kernel checks it in `tableA1_ok`. -/
def tableA1 : List St :=
  [⟨true, 33554399, 33554431, 3, 0⟩,
    ⟨true, 33554399, 0, 3, 0⟩,
    ⟨true, 33554271, 33554431, 4, 0⟩,
    ⟨true, 33554415, 33554431, 3, 0⟩,
    ⟨true, 33554415, 0, 3, 0⟩,
    ⟨true, 16777199, 33554431, 4, 0⟩,
    ⟨true, 65519, 33554431, 4, 0⟩,
    ⟨true, 495, 0, 4, 0⟩,
    ⟨true, 33554159, 33554431, 4, 0⟩,
    ⟨true, 751, 0, 4, 0⟩,
    ⟨true, 239, 33554431, 3, 0⟩,
    ⟨true, 239, 0, 3, 0⟩,
    ⟨true, 111, 0, 4, 0⟩,
    ⟨true, 175, 0, 4, 0⟩,
    ⟨true, 33554423, 33554431, 3, 0⟩,
    ⟨true, 33554423, 0, 3, 0⟩,
    ⟨true, 33554391, 33554431, 4, 0⟩,
    ⟨true, 33554407, 33554431, 4, 0⟩,
    ⟨true, 231, 0, 4, 0⟩,
    ⟨true, 71, 0, 4, 0⟩,
    ⟨true, 33554427, 33554431, 2, 0⟩,
    ⟨true, 33554427, 25165823, 2, 2⟩,
    ⟨true, 33554427, 29360127, 2, 2⟩,
    ⟨true, 33554427, 33554427, 2, 2⟩,
    ⟨true, 33554427, 33554430, 2, 2⟩,
    ⟨true, 33554427, 4096, 2, 2⟩,
    ⟨true, 33554427, 0, 2, 0⟩,
    ⟨true, 25165819, 33554431, 4, 0⟩,
    ⟨true, 29360123, 33554431, 4, 0⟩,
    ⟨true, 33550331, 0, 4, 0⟩,
    ⟨true, 33554363, 33554431, 3, 0⟩,
    ⟨true, 33554363, 0, 3, 0⟩,
    ⟨true, 33554107, 33554431, 4, 0⟩]

theorem tableA1_ok :
    stateListK2 true (pairsOf true ((CC5MixedShores.shoreChunkA1.map Prod.snd).flatten))
      (shoresWithBnd true) = tableA1 := by
  decide +kernel

end CC5MixedAutomaton
end SnarkBounds
