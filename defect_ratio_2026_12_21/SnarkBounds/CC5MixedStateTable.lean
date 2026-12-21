module

public import SnarkBounds.CC5MixedColumn
public import SnarkBounds.CC5MixedStateTableA0
public import SnarkBounds.CC5MixedStateTableA1
public import SnarkBounds.CC5MixedStateTableA2
public import SnarkBounds.CC5MixedStateTableA3
public import SnarkBounds.CC5MixedStateTableA4
public import SnarkBounds.CC5MixedStateTableA5
public import SnarkBounds.CC5MixedStateTableA6
public import SnarkBounds.CC5MixedStateTableN

@[expose] public section


/-!
# The column state table

`stateList` is the table of all column states of local charge at most four
(738 active and 362 neutral). It is the concatenation of the segments
`tableA*`, `tableN`, each checked against the reflective definition
`stateListK2` by its own kernel computation; `stateList_eq` assembles them.
-/

namespace SnarkBounds
namespace CC5MixedAutomaton

open SnarkBounds.CC5MixedPole

/-- All column states of local charge at most four, as a literal table. -/
def stateList : List St :=
  tableA0 ++ tableA1 ++ tableA2 ++ tableA3 ++ tableA4 ++ tableA5 ++ tableA6 ++ tableN

theorem shoresWithBnd_true_split :
    shoresWithBnd true =
      pairsOf true ((CC5MixedShores.shoreChunkA0.map Prod.snd).flatten) ++
      pairsOf true ((CC5MixedShores.shoreChunkA1.map Prod.snd).flatten) ++
      pairsOf true ((CC5MixedShores.shoreChunkA2.map Prod.snd).flatten) ++
      pairsOf true ((CC5MixedShores.shoreChunkA3.map Prod.snd).flatten) ++
      pairsOf true ((CC5MixedShores.shoreChunkA4.map Prod.snd).flatten) ++
      pairsOf true ((CC5MixedShores.shoreChunkA5.map Prod.snd).flatten) ++
      pairsOf true ((CC5MixedShores.shoreChunkA6.map Prod.snd).flatten) := by
  simp only [shoresWithBnd, shoreLeaves, CC5MixedShores.shoreLeavesA,
    CC5MixedShores.shoreChunksA, List.map_append, List.flatten_append, pairsOf]

theorem stateList_eq : stateListFrom (shoresWithBnd true) (shoresWithBnd false) = stateList := by
  have h1 : stateListK2 true (shoresWithBnd true) (shoresWithBnd true) =
      stateListK2 true
        (pairsOf true ((CC5MixedShores.shoreChunkA0.map Prod.snd).flatten) ++
         pairsOf true ((CC5MixedShores.shoreChunkA1.map Prod.snd).flatten) ++
         pairsOf true ((CC5MixedShores.shoreChunkA2.map Prod.snd).flatten) ++
         pairsOf true ((CC5MixedShores.shoreChunkA3.map Prod.snd).flatten) ++
         pairsOf true ((CC5MixedShores.shoreChunkA4.map Prod.snd).flatten) ++
         pairsOf true ((CC5MixedShores.shoreChunkA5.map Prod.snd).flatten) ++
         pairsOf true ((CC5MixedShores.shoreChunkA6.map Prod.snd).flatten))
        (shoresWithBnd true) :=
    congrArg (fun L => stateListK2 true L (shoresWithBnd true)) shoresWithBnd_true_split
  unfold stateListFrom stateList
  rw [h1]
  simp only [stateListK2_append]
  rw [tableA0_ok, tableA1_ok, tableA2_ok, tableA3_ok, tableA4_ok, tableA5_ok, tableA6_ok,
    tableN_ok]

theorem stateList_length_le : stateList.length ≤ 1100 := by
  decide +kernel

theorem mem_stateList_of_shores (k : Bool) (a b : Nat)
    (ha : a ∈ localShores (pole k) 4) (hb : b ∈ localShores (pole k) 4)
    (h : locS (mkSt k a b) ≤ 4) : mkSt k a b ∈ stateList := by
  rw [localShores_eq_shoreLeaves] at ha hb
  have ha' : (a, cutUpTo (pole k) (pole k).n a) ∈ shoresWithBnd k :=
    List.mem_map.mpr ⟨a, ha, rfl⟩
  have hb' : (b, cutUpTo (pole k) (pole k).n b) ∈ shoresWithBnd k :=
    List.mem_map.mpr ⟨b, hb, rfl⟩
  rw [← stateList_eq]
  unfold stateListFrom
  cases k with
  | true => exact List.mem_append_left _ (mem_stateListK2 true _ a b _ _ ha' hb' h)
  | false => exact List.mem_append_right _ (mem_stateListK2 false _ a b _ _ ha' hb' h)

end CC5MixedAutomaton
end SnarkBounds
