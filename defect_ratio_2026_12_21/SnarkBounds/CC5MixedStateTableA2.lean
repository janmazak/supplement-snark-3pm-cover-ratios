module

public import SnarkBounds.CC5MixedColumn
public import SnarkBounds.CC5MixedShores

@[expose] public section


namespace SnarkBounds
namespace CC5MixedAutomaton

open SnarkBounds.CC5MixedPole

/-- State segment `2` of the column table: the states whose first mask is a
leaf of active chunk `2`. Generated; the kernel checks it in `tableA2_ok`. -/
def tableA2 : List St :=
  [⟨true, 33554395, 33554431, 3, 0⟩,
    ⟨true, 33554395, 0, 3, 0⟩,
    ⟨true, 33554267, 33554431, 4, 0⟩,
    ⟨true, 33554331, 33554431, 4, 0⟩,
    ⟨true, 171, 0, 4, 0⟩,
    ⟨true, 11, 0, 4, 0⟩,
    ⟨true, 33554387, 33554431, 4, 0⟩,
    ⟨true, 67, 0, 4, 0⟩,
    ⟨true, 131, 0, 4, 0⟩,
    ⟨true, 3, 33554431, 3, 0⟩,
    ⟨true, 3, 0, 3, 0⟩,
    ⟨true, 33554429, 33554431, 3, 0⟩,
    ⟨true, 33554429, 0, 3, 0⟩,
    ⟨true, 33554365, 33554431, 4, 0⟩,
    ⟨true, 33554421, 33554431, 4, 0⟩,
    ⟨true, 165, 0, 4, 0⟩,
    ⟨true, 5, 0, 4, 0⟩,
    ⟨true, 33554361, 33554431, 4, 0⟩,
    ⟨true, 33554321, 33554431, 4, 0⟩,
    ⟨true, 161, 0, 4, 0⟩]

theorem tableA2_ok :
    stateListK2 true (pairsOf true ((CC5MixedShores.shoreChunkA2.map Prod.snd).flatten))
      (shoresWithBnd true) = tableA2 := by
  decide +kernel

end CC5MixedAutomaton
end SnarkBounds
