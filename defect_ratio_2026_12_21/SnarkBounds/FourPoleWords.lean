module

public import SnarkBounds.Basic
public import SnarkBounds.Boundary
public import SnarkBounds.CyclicConnectivity
public import SnarkBounds.StructuralBoundary
public import SnarkBounds.TransferTBRR
public import Mathlib.Combinatorics.SimpleGraph.Girth
public import Cubic.Basic

@[expose] public section


/-!
# Four-poles and circular composition

This module implements the connector terminology of `def:circular-word` in
`an earlier extended-results draft`.  A pole owns two ordered connectors.  A junction is
the pair of edges created when the right connector of one pole is attached to
the left connector of the next pole.

The structure below stores only finite graph data.  Structural conclusions
such as admissibility, girth, and cyclic connectivity are predicates and
theorems about that data; they are not fields of a construction package.
-/

namespace SnarkBounds

open SimpleGraph Finset

universe u v

/-- A finite simple `(2,2)`-pole with ordered left and right connectors. -/
structure FourPole where
  Vertex : Type u
  vertexFintype : Fintype Vertex
  vertexDecidableEq : DecidableEq Vertex
  graph : SimpleGraph Vertex
  graphDecidableAdj : DecidableRel graph.Adj
  left : Fin 2 -> Vertex
  right : Fin 2 -> Vertex

attribute [instance] FourPole.vertexFintype FourPole.vertexDecidableEq
  FourPole.graphDecidableAdj

/-- The side of a connector owned by a four-pole. -/
inductive ConnectorSide
  | left
  | right
  deriving DecidableEq, Repr

instance : Fintype ConnectorSide where
  elems := {.left, .right}
  complete := by intro x; cases x <;> simp

/-- The ordered two-terminal connector on the selected side of a pole. -/
def FourPole.connector (Q : FourPole) : ConnectorSide -> Fin 2 -> Q.Vertex
  | .left => Q.left
  | .right => Q.right

/-- The four terminals of a pole, forgetting their connector order. -/
def FourPole.terminals (Q : FourPole) : Finset Q.Vertex :=
  (Finset.univ.image Q.left) ∪ (Finset.univ.image Q.right)

/-- Data-level well-formedness for four distinct ordered terminals of internal
degree two.  This is deliberately separate from all cut conditions. -/
def FourPole.IsWellFormed (Q : FourPole) : Prop :=
  Function.Injective Q.left ∧
  Function.Injective Q.right ∧
  (∀ i j, Q.left i ≠ Q.right j) ∧
  ∀ z, z ∈ Q.terminals -> (SimpleGraph.incident Q.graph z).card = 2

/-- Every terminal is one edge short of cubic and every nonterminal is
already cubic. This is the local degree hypothesis used by circular closure. -/
def FourPole.IsCubicCompletion (Q : FourPole) : Prop :=
  ∀ z, if z ∈ Q.terminals then (SimpleGraph.incident Q.graph z).card = 2
    else (SimpleGraph.incident Q.graph z).card = 3

/-- One shore of a cut is a single terminal. -/
def FourPole.CutIsolatesTerminal (Q : FourPole) (X : Finset Q.Vertex) : Prop :=
  ∃ z ∈ Q.terminals, X = {z} ∨ Finset.univ \ X = {z}

/-- A shore contains exactly two of the four terminals. -/
def FourPole.CutSplitsTerminalsTwoTwo
    (Q : FourPole) (X : Finset Q.Vertex) : Prop :=
  (X ∩ Q.terminals).card = 2

/-- All terminals lie on one shore and the opposite shore is one
nonterminal vertex. -/
def FourPole.CutIsolatesNonterminalOppositeAllTerminals
    (Q : FourPole) (X : Finset Q.Vertex) : Prop :=
  (Q.terminals ⊆ X ∧
      ∃ z, z ∉ Q.terminals ∧ Finset.univ \ X = {z}) ∨
  (Q.terminals ⊆ Finset.univ \ X ∧
      ∃ z, z ∉ Q.terminals ∧ X = {z})

/-- The cut-admissibility conditions used by `lem:edge-pair-pole` and
`lem:distance-closure`.  Terminal adjacency is intentionally not excluded. -/
def CutAdmissibleFourPole (Q : FourPole) : Prop :=
  Q.IsWellFormed ∧
  Q.IsCubicCompletion ∧
  Q.graph.Connected ∧
  5 ≤ Q.graph.girth ∧
  SimpleGraph.HasNoBridge Q.graph ∧
  (∀ X : Finset Q.Vertex,
    (SimpleGraph.edgeBoundary Q.graph X).card = 2 ->
      Q.CutIsolatesTerminal X ∨ Q.CutSplitsTerminalsTwoTwo X) ∧
  ∀ X : Finset Q.Vertex,
    (SimpleGraph.edgeBoundary Q.graph X).card = 3 ->
    (Q.terminals ⊆ X ∨ Q.terminals ⊆ Finset.univ \ X) ->
      Q.CutIsolatesNonterminalOppositeAllTerminals X

/-- The stronger admissibility predicate from `lem:closure`: a
cut-admissible pole whose distinct terminals are pairwise nonadjacent. -/
def AdmissibleFourPole (Q : FourPole) : Prop :=
  CutAdmissibleFourPole Q ∧
  ∀ x ∈ Q.terminals, ∀ y ∈ Q.terminals, x ≠ y -> ¬Q.graph.Adj x y

/-- Vertices of a word are a dependent sum of a macro position and a vertex
of the pole at that position.  No unused fixed-width vertices are allocated. -/
abbrev FourPoleWordVertex {Letter : Type v} (Q : Letter -> FourPole)
    {n : Nat} (W : Fin n -> Letter) :=
  (i : Fin n) ×' (Q (W i)).Vertex

/-- Adjacency contributed inside one pole of a word. -/
def fourPoleInternalRel {Letter : Type v} (Q : Letter -> FourPole)
    {n : Nat} (W : Fin n -> Letter)
    (x y : FourPoleWordVertex Q W) : Prop :=
  ∃ h : x.1 = y.1,
    (Q (W x.1)).graph.Adj x.2 (h ▸ y.2)

/-- Adjacency contributed by attaching two compatible connectors.  The two
edges with the same position form the junction owned by that attachment. -/
def fourPoleJunctionRel {Letter : Type v} (Q : Letter -> FourPole)
    {n : Nat} [NeZero n] (W : Fin n -> Letter)
    (x y : FourPoleWordVertex Q W) : Prop :=
  ∃ i : Fin n, ∃ lane : Fin 2,
    (x = ⟨i, (Q (W i)).right lane⟩ ∧
      y = ⟨finNext n i, (Q (W (finNext n i))).left lane⟩) ∨
    (y = ⟨i, (Q (W i)).right lane⟩ ∧
      x = ⟨finNext n i, (Q (W (finNext n i))).left lane⟩)

/-- The explicit incidence relation of a circular word of four-poles. -/
def fourPoleCircularRel {Letter : Type v} (Q : Letter -> FourPole)
    {n : Nat} [NeZero n] (W : Fin n -> Letter)
    (x y : FourPoleWordVertex Q W) : Prop :=
  fourPoleInternalRel Q W x y ∨ fourPoleJunctionRel Q W x y

instance fourPoleInternalRelDecidable {Letter : Type v} (Q : Letter -> FourPole)
    {n : Nat} (W : Fin n -> Letter) : DecidableRel (fourPoleInternalRel Q W) :=
  fun x y => by
    by_cases h : x.1 = y.1
    · letI : Decidable ((Q (W x.1)).graph.Adj x.2 (h ▸ y.2)) :=
        (Q (W x.1)).graphDecidableAdj x.2 (h ▸ y.2)
      apply decidable_of_iff ((Q (W x.1)).graph.Adj x.2 (h ▸ y.2))
      constructor
      · exact fun hadj => ⟨h, hadj⟩
      · rintro ⟨h', hadj⟩
        have hh : h' = h := Subsingleton.elim _ _
        simpa [hh] using hadj
    · exact isFalse (fun hex => h hex.choose)

instance fourPoleJunctionRelDecidable {Letter : Type v} (Q : Letter -> FourPole)
    {n : Nat} [NeZero n] (W : Fin n -> Letter) :
    DecidableRel (fourPoleJunctionRel Q W) := fun x y => by
  unfold fourPoleJunctionRel
  infer_instance

instance fourPoleCircularRelDecidable {Letter : Type v} (Q : Letter -> FourPole)
    {n : Nat} [NeZero n] (W : Fin n -> Letter) :
    DecidableRel (fourPoleCircularRel Q W) := fun x y => by
  unfold fourPoleCircularRel
  infer_instance

/-- Circular composition of a word of compatible four-poles. -/
def fourPoleCircularGraph {Letter : Type v} (Q : Letter -> FourPole)
    {n : Nat} [NeZero n] (W : Fin n -> Letter) :
    SimpleGraph (FourPoleWordVertex Q W) :=
  SimpleGraph.fromRel (fourPoleCircularRel Q W)

instance fourPoleCircularGraphDecidableAdj {Letter : Type v}
    (Q : Letter -> FourPole)
    {n : Nat} [NeZero n] (W : Fin n -> Letter) :
    DecidableRel (fourPoleCircularGraph Q W).Adj :=
  by
    intro x y
    change Decidable (x ≠ y ∧
      (fourPoleCircularRel Q W x y ∨ fourPoleCircularRel Q W y x))
    exact @instDecidableAnd _ _ inferInstance
      (@instDecidableOr _ _
        (fourPoleCircularRelDecidable Q W x y)
        (fourPoleCircularRelDecidable Q W y x))

/-- The two new edges in the junction following position `i`. -/
def fourPoleJunction {Letter : Type v} (Q : Letter -> FourPole)
    {n : Nat} [NeZero n] (W : Fin n -> Letter) (i : Fin n) :
    Finset (Sym2 (FourPoleWordVertex Q W)) :=
  Finset.univ.image fun lane : Fin 2 =>
    s(⟨i, (Q (W i)).right lane⟩,
      ⟨finNext n i, (Q (W (finNext n i))).left lane⟩)

/-- All attachment edges of a circular word. -/
def fourPoleJunctionEdges {Letter : Type v} (Q : Letter -> FourPole)
    {n : Nat} [NeZero n] (W : Fin n -> Letter) :
    Finset (Sym2 (FourPoleWordVertex Q W)) :=
  Finset.univ.biUnion (fourPoleJunction Q W)

/-- Embed the vertex set of the pole at `i` into the circular composition. -/
def fourPoleVertexEmbedding {Letter : Type v} (Q : Letter -> FourPole)
    {n : Nat} (W : Fin n -> Letter) (i : Fin n) :
    (Q (W i)).Vertex ↪ FourPoleWordVertex Q W where
  toFun := fun z => ⟨i, z⟩
  inj' := by
    intro x y h
    cases h
    rfl

/-- Internal edges of the pole at one position, embedded in the word. -/
def fourPoleInternalEdges {Letter : Type v} (Q : Letter -> FourPole)
    {n : Nat} (W : Fin n -> Letter) (i : Fin n) :
    Finset (Sym2 (FourPoleWordVertex Q W)) :=
  (Q (W i)).graph.edgeFinset.image fun edge =>
    Sym2.map (fourPoleVertexEmbedding Q W i) edge

/-- Outgoing-edge charging convention: internal edges and the following
junction are charged to the current pole. -/
def fourPoleChargedEdges {Letter : Type v} (Q : Letter -> FourPole)
    {n : Nat} [NeZero n] (W : Fin n -> Letter) (i : Fin n) :
    Finset (Sym2 (FourPoleWordVertex Q W)) :=
  fourPoleInternalEdges Q W i ∪ fourPoleJunction Q W i

/-- Every embedded internal edge is an edge of the circular composition. -/
theorem fourPoleInternalEdges_subset_edgeFinset
    {Letter : Type v} (Q : Letter -> FourPole)
    {n : Nat} [NeZero n] (W : Fin n -> Letter) (i : Fin n) :
    fourPoleInternalEdges Q W i ⊆ (fourPoleCircularGraph Q W).edgeFinset := by
  intro edge hedge
  simp only [fourPoleInternalEdges, Finset.mem_image] at hedge
  obtain ⟨localEdge, hlocalEdge, rfl⟩ := hedge
  induction localEdge using Sym2.ind with
  | _ x y =>
      rw [Sym2.map_mk]
      rw [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet] at hlocalEdge ⊢
      change (SimpleGraph.fromRel (fourPoleCircularRel Q W)).Adj
        ⟨i, x⟩ ⟨i, y⟩
      rw [SimpleGraph.fromRel_adj]
      refine ⟨?_, Or.inl (Or.inl ⟨rfl, hlocalEdge⟩)⟩
      intro hxy
      cases hxy
      exact hlocalEdge.ne rfl

private lemma finNext_ne_self_aux {n : Nat} [NeZero n] (hn2 : 2 <= n) (k : Fin n) :
    finNext n k ≠ k := by
  intro h
  have hv := congrArg Fin.val h
  simp only [finNext] at hv
  by_cases h1 : k.val + 1 = n
  · rw [h1, Nat.mod_self] at hv
    omega
  · rw [Nat.mod_eq_of_lt (by omega : k.val + 1 < n)] at hv
    omega

/-- Every edge created by attachment is an edge of the circular composition. -/
theorem fourPoleJunction_subset_edgeFinset
    {Letter : Type v} (Q : Letter -> FourPole)
    {n : Nat} [NeZero n] (W : Fin n -> Letter) (hn2 : 2 <= n) (i : Fin n) :
    fourPoleJunction Q W i ⊆ (fourPoleCircularGraph Q W).edgeFinset := by
  intro edge hedge
  simp only [fourPoleJunction, Finset.mem_image] at hedge
  obtain ⟨lane, _, rfl⟩ := hedge
  rw [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet]
  change (SimpleGraph.fromRel (fourPoleCircularRel Q W)).Adj
    ⟨i, (Q (W i)).right lane⟩
    ⟨finNext n i, (Q (W (finNext n i))).left lane⟩
  rw [SimpleGraph.fromRel_adj]
  refine ⟨?_, Or.inl (Or.inr ?_)⟩
  · intro h
    have hi := congrArg (fun z : FourPoleWordVertex Q W => z.1) h
    exact (finNext_ne_self_aux hn2 i) hi.symm
  · exact ⟨i, lane, Or.inl ⟨rfl, rfl⟩⟩

/-- The outgoing charged sets cover the graph edge finset exactly. -/
theorem fourPole_edgeFinset_eq_biUnion_chargedEdges
    {Letter : Type v} (Q : Letter -> FourPole)
    {n : Nat} [NeZero n] (W : Fin n -> Letter) (hn2 : 2 <= n) :
    (fourPoleCircularGraph Q W).edgeFinset =
      Finset.univ.biUnion (fourPoleChargedEdges Q W) := by
  apply Finset.Subset.antisymm
  · intro edge hedge
    induction edge using Sym2.ind with
    | _ x y =>
        have internal_charged : forall x y : FourPoleWordVertex Q W,
            fourPoleInternalRel Q W x y ->
            s(x, y) ∈ Finset.univ.biUnion (fourPoleChargedEdges Q W) := by
          intro x y hrel
          rcases x with ⟨ix, vx⟩
          rcases y with ⟨iy, vy⟩
          obtain ⟨hiy, hlocal⟩ := hrel
          dsimp at hiy
          subst iy
          simp only [Finset.mem_biUnion, Finset.mem_univ, true_and]
          refine ⟨ix, Finset.mem_union_left _ ?_⟩
          simp only [fourPoleInternalEdges, Finset.mem_image]
          refine ⟨s(vx, vy), ?_, ?_⟩
          · rw [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet]
            exact hlocal
          · rw [Sym2.map_mk]
            rfl
        have junction_charged : forall x y : FourPoleWordVertex Q W,
            fourPoleJunctionRel Q W x y ->
            s(x, y) ∈ Finset.univ.biUnion (fourPoleChargedEdges Q W) := by
          intro x y hrel
          obtain ⟨i, lane, hxy | hxy⟩ := hrel
          · rcases hxy with ⟨rfl, rfl⟩
            simp only [Finset.mem_biUnion, Finset.mem_univ, true_and]
            refine ⟨i, Finset.mem_union_right _ ?_⟩
            exact Finset.mem_image.mpr ⟨lane, Finset.mem_univ _, rfl⟩
          · rcases hxy with ⟨rfl, rfl⟩
            simp only [Finset.mem_biUnion, Finset.mem_univ, true_and]
            refine ⟨i, Finset.mem_union_right _ ?_⟩
            exact Finset.mem_image.mpr ⟨lane, Finset.mem_univ _, Sym2.eq_swap⟩
        rw [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet] at hedge
        change (SimpleGraph.fromRel (fourPoleCircularRel Q W)).Adj x y at hedge
        rw [SimpleGraph.fromRel_adj] at hedge
        rcases hedge.2 with hrel | hrel
        · exact hrel.elim (internal_charged x y) (junction_charged x y)
        · simpa only [Sym2.eq_swap] using
            hrel.elim (internal_charged y x) (junction_charged y x)
  · intro edge hedge
    simp only [Finset.mem_biUnion, Finset.mem_univ, true_and] at hedge
    obtain ⟨i, hi⟩ := hedge
    rcases Finset.mem_union.mp hi with hinternal | hjunction
    · exact fourPoleInternalEdges_subset_edgeFinset Q W i hinternal
    · exact fourPoleJunction_subset_edgeFinset Q W hn2 i hjunction

private lemma finNext_two_step_ne {n : Nat} [NeZero n] (hn : 3 ≤ n) (k : Fin n) :
    finNext n (finNext n k) ≠ k := by
  intro h
  have hv := congrArg Fin.val h
  simp only [finNext] at hv
  have hk := k.isLt
  by_cases h1 : k.val + 1 < n
  · rw [Nat.mod_eq_of_lt h1] at hv
    by_cases h2 : k.val + 2 < n
    · rw [Nat.mod_eq_of_lt h2] at hv
      omega
    · have h2 : k.val + 2 = n := by omega
      rw [h2, Nat.mod_self] at hv
      omega
  · have h1 : k.val + 1 = n := by omega
    rw [h1, Nat.mod_self] at hv
    rw [Nat.mod_eq_of_lt (by omega : 1 < n)] at hv
    omega

/-- Under the normal circular-word length and terminal hypotheses, different
positions own disjoint charged edge sets. -/
theorem fourPoleChargedEdges_disjoint
    {Letter : Type v} (Q : Letter -> FourPole)
    {n : Nat} [NeZero n] (W : Fin n -> Letter)
    (hn : 3 ≤ n)
    (i j : Fin n) (hij : i ≠ j) :
    Disjoint (fourPoleChargedEdges Q W i)
      (fourPoleChargedEdges Q W j) := by
  have hn2 : 2 ≤ n := by omega
  have wordFst_eq : ∀ {a b : FourPoleWordVertex Q W} (h : a = b),
      (a.1 : Fin n) = b.1 := fun h =>
    congrArg (fun z : FourPoleWordVertex Q W => z.1) h
  have internal_repr : ∀ (k : Fin n) (e : Sym2 (FourPoleWordVertex Q W)),
      e ∈ fourPoleInternalEdges Q W k ->
      ∃ u v : (Q (W k)).Vertex,
        e = s((⟨k, u⟩ : FourPoleWordVertex Q W), (⟨k, v⟩ : FourPoleWordVertex Q W)) := by
    intro k e he
    simp only [fourPoleInternalEdges, Finset.mem_image] at he
    obtain ⟨localEdge, _hloc, rfl⟩ := he
    induction localEdge using Sym2.ind with
    | _ u v =>
        refine ⟨u, v, ?_⟩
        rw [Sym2.map_mk]
        rfl
  have junction_repr : ∀ (k : Fin n) (e : Sym2 (FourPoleWordVertex Q W)),
      e ∈ fourPoleJunction Q W k ->
      ∃ lane : Fin 2,
        e = s((⟨k, (Q (W k)).right lane⟩ : FourPoleWordVertex Q W),
              (⟨finNext n k, (Q (W (finNext n k))).left lane⟩ : FourPoleWordVertex Q W)) := by
    intro k e he
    simp only [fourPoleJunction, Finset.mem_image] at he
    obtain ⟨lane, _, rfl⟩ := he
    exact ⟨lane, rfl⟩
  rw [Finset.disjoint_left]
  intro e he_i he_j
  simp only [fourPoleChargedEdges, Finset.mem_union] at he_i he_j
  rcases he_i with hi | hi
  · rcases he_j with hj | hj
    · -- internal vs internal: both edges live inside their own column
      obtain ⟨u, v, he1⟩ := internal_repr i e hi
      subst he1
      obtain ⟨u', v', he2⟩ := internal_repr j _ hj
      rcases Sym2.eq_iff.mp he2 with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact hij (congrArg (fun z : FourPoleWordVertex Q W => z.1) h1)
      · exact hij (congrArg (fun z : FourPoleWordVertex Q W => z.1) h1)
    · -- internal i versus junction j: the junction leaves column j
      obtain ⟨u, v, he1⟩ := internal_repr i e hi
      subst he1
      obtain ⟨lane, he2⟩ := junction_repr j _ hj
      rcases Sym2.eq_iff.mp he2 with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact hij (congrArg (fun z : FourPoleWordVertex Q W => z.1) h1)
      · have h1' : i = finNext n j :=
          congrArg (fun z : FourPoleWordVertex Q W => z.1) h1
        have h2' : i = j :=
          congrArg (fun z : FourPoleWordVertex Q W => z.1) h2
        exact finNext_ne_self_aux hn2 j (h1'.symm.trans h2')
  · rcases he_j with hj | hj
    · -- junction i versus internal j: the junction leaves column i
      obtain ⟨lane, he1⟩ := junction_repr i e hi
      subst he1
      obtain ⟨u, v, he2⟩ := internal_repr j _ hj
      rcases Sym2.eq_iff.mp he2 with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact hij (congrArg (fun z : FourPoleWordVertex Q W => z.1) h1)
      · exact hij (congrArg (fun z : FourPoleWordVertex Q W => z.1) h1)
    · -- junction versus junction: two consecutive junctions cannot share an
      -- edge when n >= 3
      obtain ⟨lane1, he1⟩ := junction_repr i e hi
      subst he1
      obtain ⟨lane2, he2⟩ := junction_repr j _ hj
      rcases Sym2.eq_iff.mp he2 with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact hij (congrArg (fun z : FourPoleWordVertex Q W => z.1) h1)
      · have h1' : i = finNext n j :=
          congrArg (fun z : FourPoleWordVertex Q W => z.1) h1
        have h2' : finNext n i = j :=
          congrArg (fun z : FourPoleWordVertex Q W => z.1) h2
        rw [h1'] at h2'
        exact finNext_two_step_ne hn j h2'

/-- `cast` along any type equality is injective on the source type. -/
theorem cast_eq_injective {α β : Sort u} (e : α = β)
    {x y : α} (h : cast e x = cast e y) : x = y := by
  have h1 : HEq x (cast e x) := (cast_heq e x).symm
  have h2 : HEq (cast e y) y := cast_heq e y
  have hmid : HEq (cast e x) (cast e y) := heq_of_eq h
  exact eq_of_heq ((h1.trans hmid).trans h2)

/-- Transport a vertex of the pole with letter `l` into the fiber at
position `i` of a word whose letter at position `i` equals `l`.  This hides
the `Eq.rec` behind the fiber-type dependence of `FourPole.Vertex`. -/
def fourPoleFiberCast {Letter : Type v} (Q : Letter -> FourPole)
    {n : Nat} (W : Fin n -> Letter) {l : Letter} (i : Fin n)
    (hi : W i = l) : (Q l).Vertex -> FourPoleWordVertex Q W :=
  fun u => ⟨i, cast (congrArg (fun l' => (Q l').Vertex) hi.symm) u⟩

theorem fourPoleFiberCast_injective {Letter : Type v} (Q : Letter -> FourPole)
    {n : Nat} (W : Fin n -> Letter) {l : Letter} (i : Fin n)
    (hi : W i = l) : Function.Injective (fourPoleFiberCast Q W i hi) := by
  intro u v huv
  have h2 : cast (congrArg (fun l' => (Q l').Vertex) hi.symm) u =
      cast (congrArg (fun l' => (Q l').Vertex) hi.symm) v := by
    have h := huv
    simp only [fourPoleFiberCast, PSigma.mk.injEq, heq_eq_eq, true_and] at h
    exact h
  exact cast_eq_injective _ h2

/-- Transported fiber vertices keep local adjacency: an internal edge of the
pole with letter `l` becomes an edge of the circular composition. -/
theorem fourPoleFiberCast_adj {Letter : Type v} (Q : Letter -> FourPole)
    {n : Nat} [NeZero n] (W : Fin n -> Letter) {l : Letter} {i : Fin n}
    (hi : W i = l) {u v : (Q l).Vertex} (huv : (Q l).graph.Adj u v) :
    (fourPoleCircularGraph Q W).Adj (fourPoleFiberCast Q W i hi u)
      (fourPoleFiberCast Q W i hi v) := by
  subst hi
  have hdec : forall (heq : (⟨i, u⟩ : FourPoleWordVertex Q W) = ⟨i, v⟩), u = v := by
    intro heq
    have h := heq
    simp only [PSigma.mk.injEq, heq_eq_eq, true_and] at h
    exact h
  simp only [fourPoleFiberCast, cast_eq]
  change (SimpleGraph.fromRel (fourPoleCircularRel Q W)).Adj ⟨i, u⟩ ⟨i, v⟩
  rw [SimpleGraph.fromRel_adj]
  refine ⟨fun heq => huv.ne (hdec heq), ?_⟩
  exact Or.inl (Or.inl (Exists.intro rfl huv))

end SnarkBounds
