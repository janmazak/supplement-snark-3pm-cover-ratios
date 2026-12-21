module

public import SnarkBounds.MacroGraphProperties
public import SnarkBounds.AlternatingWordGraph

@[expose] public section


/-!
# Macro-word connectivity compatibility facade

The macro specialization and alternating-word consequences are compiled
separately to keep their expensive elaboration paths independent.
-/
