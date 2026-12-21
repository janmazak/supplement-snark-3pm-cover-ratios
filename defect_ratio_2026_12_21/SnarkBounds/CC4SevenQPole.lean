module

public import SnarkBounds.CC4SevenQPole.Data
public import SnarkBounds.CC4SevenQPole.Shape
public import SnarkBounds.CC4SevenQPole.CubicCompletion

@[expose] public section


/-!
# The cc4 pole `Q = (2,9; 20,30)`: edges and basic finite facts

`Q` is the order-32 graph `g_best` (graph6 `_CGG??AG...`, see `replay/cc4/G32.g6`) with the
edges `{2,9}` and `{20,30}` deleted.  This module holds only the data of `Q` (edge list, pole,
well-formedness, cubic completion, nonadjacency of the terminals); the transfer statements live in
`CC4SevenEighths.lean`, and the cut-admissibility of `Q` in `CC4SevenQCutAdmissible.lean`.
-/
