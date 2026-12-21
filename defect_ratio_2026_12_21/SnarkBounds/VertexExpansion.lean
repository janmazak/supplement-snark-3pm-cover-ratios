module

public import SnarkBounds.ColumnWordGraph
public import SnarkBounds.PetersenExpansion
public import SnarkBounds.ExpansionConnectivity

@[expose] public section


/-!
# Vertex-expansion compatibility facade

The implementation is split by dependency layer:

* `ColumnWordGraph` contains the finite column model and macro-word graph;
* `PetersenExpansion` contains the Petersen replacement and coverage arguments;
* `ExpansionConnectivity` contains cubicity, cyclic-connectivity, girth, and
  bridge consequences.

This facade preserves the original import path for downstream files.
-/
