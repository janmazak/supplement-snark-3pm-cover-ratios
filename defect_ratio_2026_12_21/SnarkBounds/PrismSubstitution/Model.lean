module

public import Cubic.Matching.External.Edmonds

@[expose] public section

namespace SnarkBounds

/-- Vertices of the unreplaced class, and the surviving vertices of each piece. -/
abbrev PrismSubstitutionVertex {I : Type*} (V : I → Type*) (d : (i : I) → V i) :=
  I ⊕ (Σ i, {v : V i // v ≠ d i})

/-- The edge correspondence for vertex substitution on one side of a
properly 3-edge-coloured cubic bipartite graph. Both sides of the original
bipartition are indexed by `I`. Each colour pairs the two classes, and the
three edges at each deleted vertex can be assigned to the colours in any order. -/
structure PrismSubstitution {I : Type*} {V : I → Type*}
    (B : (i : I) → SimpleGraph (V i)) (d : (i : I) → V i)
    (G : SimpleGraph (PrismSubstitutionVertex V d)) where
  join : Fin 3 → I ≃ I
  port : (i : I) → Fin 3 ≃ {e : (B i).edgeSet // d i ∈ e.val}
  edgeCopy : (Σ i, (B i).edgeSet) ≃ G.edgeSet
  piece_inc (i : I) (v : {v : V i // v ≠ d i}) (f : Σ i, (B i).edgeSet) :
    (Sum.inr ⟨i, v⟩ : PrismSubstitutionVertex V d) ∈ (edgeCopy f).val ↔
      ∃ e : (B i).edgeSet, f = ⟨i, e⟩ ∧ v.val ∈ e.val
  outer_inc (y : I) (f : Σ i, (B i).edgeSet) :
    (Sum.inl y : PrismSubstitutionVertex V d) ∈ (edgeCopy f).val ↔
      ∃ c : Fin 3, f = ⟨(join c).symm y, (port ((join c).symm y) c).val⟩

namespace PrismSubstitution

variable {I : Type*} {V : I → Type*} {B : (i : I) → SimpleGraph (V i)}
  {d : (i : I) → V i} {G : SimpleGraph (PrismSubstitutionVertex V d)}

/-- The edge incident with `d i` whose copy has joining colour `c`. -/
def portEdge (D : PrismSubstitution B d G) (i : I) (c : Fin 3) : (B i).edgeSet :=
  (D.port i c).val

/-- The copy in the substituted graph of an edge of `B i`. -/
def copy (D : PrismSubstitution B d G) (i : I) (e : (B i).edgeSet) :
    Sym2 (PrismSubstitutionVertex V d) :=
  (D.edgeCopy ⟨i, e⟩).val

end PrismSubstitution

end SnarkBounds
