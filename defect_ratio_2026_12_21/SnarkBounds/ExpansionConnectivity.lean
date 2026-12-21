module

public import SnarkBounds.MacroWordConnectivity
public import SnarkBounds.PetersenExpansion
public import Cubic.Connectivity

@[expose] public section


/-!
# Connectivity and girth compatibility facade

The macro-word construction results and the generic cubic-graph bridge lemmas
are compiled separately so work on either layer does not re-elaborate the other.
-/
