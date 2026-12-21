module

public import SnarkBounds.Boundary
public import SnarkBounds.Optimization
public import Cubic.Matching.External.Edmonds

@[expose] public section


/-!
# Paper-facing graph predicates

These small predicates are shared by every interval construction. Keeping
them outside `VertexExpansion` prevents higher-connectivity modules from
depending on the cyclic-connectivity-3 implementation.
-/

namespace SnarkBounds

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Exact maximum three-matching coverage, including a witness that a perfect
matching exists. -/
def MaxCoveredThreeEq (G : SimpleGraph V) [DecidableRel G.Adj] (k : Nat) : Prop :=
  ∃ _ : Cubic.Matching.PerfectMatchingEdges G,
    @maxCovered V inferInstance inferInstance G inferInstance 3 = k

/-- The ratio statement `m_3(G) = p/q`, written without division. -/
def CoverageRatioEq (G : SimpleGraph V) [DecidableRel G.Adj] (p q : Nat) : Prop :=
  ∃ _ : Cubic.Matching.PerfectMatchingEdges G,
    q * @maxCovered V inferInstance inferInstance G inferInstance 3 =
      p * G.edgeFinset.card

/-- Exact colouring defect `df(G) = d`. -/
def ColouringDefectEq (G : SimpleGraph V) [DecidableRel G.Adj] (d : Nat) : Prop :=
  MaxCoveredThreeEq G (G.edgeFinset.card - d)

/-- Broad snark convention used by the paper. -/
def IsSnark (G : SimpleGraph V) [DecidableRel G.Adj] : Prop :=
  G.Connected ∧ IsCubic G ∧ SimpleGraph.HasNoBridge G ∧
    ∃ _ : Cubic.Matching.PerfectMatchingEdges G,
      0 < G.edgeFinset.card -
        @maxCovered V inferInstance inferInstance G inferInstance 3

end SnarkBounds
