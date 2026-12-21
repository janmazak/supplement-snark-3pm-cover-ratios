module

public import SnarkBounds.FourPoleWords
public import Cubic.GraphData

@[expose] public section


/-! Edges and pole data of `Q` (cc4 pole). -/

namespace SnarkBounds

open SimpleGraph Finset

/-- Internal edges of the pole `Q`: `g_best` minus `{2,9}` and `{20,30}`
(46 edges).  The two outgoing connector edges make `|E(Q)| = 48`. -/
def cc4SevenQEdges : Finset (Sym2 (Fin 32)) :=
  ([  s(0,3), s(0,10), s(0,14), s(1,11), s(1,18), s(1,20),
  s(2,4), s(2,24), s(3,13), s(3,15), s(4,5), s(4,10),
  s(5,16), s(5,22), s(6,8), s(6,26), s(6,30), s(7,15),
  s(7,24), s(7,28), s(8,25), s(8,29), s(9,19), s(9,27),
  s(10,11), s(11,21), s(12,13), s(12,14), s(12,25), s(13,16),
  s(14,17), s(15,17), s(16,17), s(18,19), s(18,22), s(19,21),
  s(20,23), s(21,23), s(22,23), s(24,25), s(26,27), s(26,28),
  s(27,29), s(28,31), s(29,31), s(30,31)] : List (Sym2 (Fin 32))).toFinset

/-- The four-pole `Q = (2,9; 20,30)`. -/
abbrev cc4SevenQPole : FourPole where
  Vertex := Fin 32
  vertexFintype := inferInstance
  vertexDecidableEq := inferInstance
  graph := Cubic.GraphData.graphOfEdgeFinset cc4SevenQEdges
  graphDecidableAdj := Cubic.GraphData.graphOfEdgeFinsetDecidableAdj cc4SevenQEdges
  left | 0 => 2 | 1 => 9
  right | 0 => 20 | 1 => 30

theorem cc4SevenQEdges_card : cc4SevenQEdges.card = 46 := by
  decide +kernel

end SnarkBounds
