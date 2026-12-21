module

public import SnarkBounds.CC5Construction.DPole

@[expose] public section


/-!
# Colour graph of the pole `D`: definitions

The two-sided colour graph on `CC5Side × DVertexCC5`: two copies of the pole `D`, joined by one
edge between the terminal-12 vertices of the two sides. This module gives its adjacency,
bounded neighbour lists and the per-side triangle and four-cycle checks. The checks are decided
one side per module (`SnarkBounds.CC5Construction.ColGraphFourA` and its siblings).
-/

namespace SnarkBounds

open SimpleGraph Finset

def cc5ColGraphRel (a b : CC5Side × DVertexCC5) : Prop :=
  (a.1 = b.1 ∧ dGraph.Adj a.2 b.2) ∨
  (a.1 = .A ∧ b.1 = .B ∧ a.2 = 12 ∧ b.2 = 12) ∨
  (a.1 = .B ∧ b.1 = .A ∧ a.2 = 12 ∧ b.2 = 12)

instance : DecidableRel cc5ColGraphRel := by
  intro a b
  dsimp [cc5ColGraphRel]
  infer_instance

def cc5ColGraph : SimpleGraph (CC5Side × DVertexCC5) :=
  SimpleGraph.fromRel cc5ColGraphRel

instance : DecidableRel cc5ColGraph.Adj := by
  intro a b
  change Decidable (a ≠ b ∧ (cc5ColGraphRel a b ∨ cc5ColGraphRel b a))
  infer_instance

/-! The four-cycle and triangle checks below quantify only over the bounded neighbour lists
(branching factor at most three), not over all four or three arbitrary vertices.
`mem_cc5ColGraphVertices` and the following lemmas connect this bounded enumeration back to
the graph adjacency proposition, so the public conclusion remains unrestricted. -/

def cc5ColGraphVertices : List (CC5Side × DVertexCC5) :=
  [CC5Side.A, CC5Side.B].flatMap fun s =>
    (List.finRange 25).map fun v => (s, v)

lemma mem_cc5ColGraphVertices (v : CC5Side × DVertexCC5) :
    v ∈ cc5ColGraphVertices := by
  rcases v with ⟨s, u⟩
  simp [cc5ColGraphVertices, List.mem_map, List.mem_finRange]
  cases s <;> simp

def cc5ColGraphAdjB (a b : CC5Side × DVertexCC5) : Bool :=
  decide (cc5ColGraph.Adj a b)

def cc5ColGraphNeighbors (u : CC5Side × DVertexCC5) :
    List (CC5Side × DVertexCC5) :=
  cc5ColGraphVertices.filter fun v => cc5ColGraphAdjB u v

/-- The vertices of one side of the colour graph. -/
def cc5ColGraphSideVertices (s : CC5Side) : List (CC5Side × DVertexCC5) :=
  (List.finRange 25).map fun v => (s, v)

/-- Four-cycle check from a start vertex `a`, on the bounded neighbour lists. -/
def cc5ColGraphFourOK (a : CC5Side × DVertexCC5) : Bool :=
  (cc5ColGraphNeighbors a).all fun b =>
    ((cc5ColGraphNeighbors b).filter fun x => x != a).all fun c =>
      ((cc5ColGraphNeighbors c).filter fun x => x != b).all fun d =>
        !(d != a && cc5ColGraphAdjB d a)

/-- Triangle check from a start vertex `a`, on the bounded neighbour lists: every
triangle `a b c` has `b` a neighbour of `a` and `c` a neighbour of `b`. -/
def cc5ColGraphTriOK (a : CC5Side × DVertexCC5) : Bool :=
  (cc5ColGraphNeighbors a).all fun b =>
    (cc5ColGraphNeighbors b).all fun c =>
      !cc5ColGraphAdjB c a

/-- The four-cycle check over the start vertices of one side. -/
def cc5ColGraph_no_four_cycle_side (s : CC5Side) : Bool :=
  (cc5ColGraphSideVertices s).all cc5ColGraphFourOK

/-- The triangle check over the start vertices of one side. -/
def cc5ColGraph_no_triangle_side (s : CC5Side) : Bool :=
  (cc5ColGraphSideVertices s).all cc5ColGraphTriOK

end SnarkBounds
