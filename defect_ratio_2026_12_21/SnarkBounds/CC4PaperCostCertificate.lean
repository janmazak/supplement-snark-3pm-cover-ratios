module

public import SnarkBounds.CC4SevenQLocal
public import Init.Data.BitVec.Basic

@[expose] public section

namespace SnarkBounds.CC4PaperCost

/-- Positions of the three edges at each vertex of Q. Positions 0 through 45
index links as in `qEdges`. Positions 46 through 49 index the four dangling
edges in left-to-right connector order. -/
def qIncidence : List (Nat × Nat × Nat) :=
  [
    (0, 1, 2), (17, 25, 27), (14, 21, 46), (0, 3, 4),
    (5, 14, 15), (15, 16, 24), (37, 38, 45), (13, 20, 23),
    (33, 37, 39), (36, 42, 47), (1, 5, 6), (6, 17, 18),
    (7, 8, 19), (3, 8, 11), (2, 7, 9), (4, 10, 13),
    (11, 12, 16), (9, 10, 12), (25, 26, 29), (28, 29, 36),
    (27, 32, 48), (18, 28, 30), (24, 26, 31), (30, 31, 32),
    (20, 21, 22), (19, 22, 33), (34, 38, 41), (41, 42, 43),
    (23, 34, 35), (39, 40, 43), (44, 45, 49), (35, 40, 44)]

def qDanglingOwners : List Nat := [2, 9, 20, 30]

/-- The SAT clauses use the certified link incidence list, augmented by one edge
at each of the four end-vertices of Q. -/
theorem qIncidence_spec :
    qIncidence.map (fun (a,b,c) => [a,b,c]) =
      (List.range 32).map (fun v =>
        ((CC4SevenQLocal.qCons.getD v ([], true)).1) ++
          ((List.range 4).filter (fun i => qDanglingOwners[i]? == some v)).map (46 + ·)) := by
  decide +kernel

def exactlyOne (a b c : Bool) : Bool :=
  (a && !b && !c) || (!a && b && !c) || (!a && !b && c)

def qMatchingBV (x : BitVec 50) : Bool :=
  qIncidence.all fun (i,j,k) => exactlyOne (x.getLsbD i) (x.getLsbD j) (x.getLsbD k)

def assignedMask : BitVec 50 := 914793674309631

def countBits (x : BitVec 50) : Nat → BitVec 7
  | 0 => 0
  | n + 1 => countBits x n + if x.getLsbD n then 1 else 0

/-- A repeated use is counted once for each of the last two matchings that
uses an assigned edge already used by an earlier matching. -/
def excessBV (a b c : BitVec 50) : BitVec 7 :=
  countBits (a &&& b &&& assignedMask) 50 +
    countBits ((a ||| b) &&& c &&& assignedMask) 50

end SnarkBounds.CC4PaperCost
