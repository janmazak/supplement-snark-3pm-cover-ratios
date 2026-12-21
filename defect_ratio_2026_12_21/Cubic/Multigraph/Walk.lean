module
public import Cubic.Multigraph.Degree
public import Mathlib.Combinatorics.Graph.Simple
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
@[expose] public section

/-!
# Edge-identified walks in multigraphs

Unlike `SimpleGraph.Walk`, these walks remember the edge used at each step. Thus
parallel edges give different walks and a loop gives a walk of length one.
-/

namespace Graph

universe u v

variable {α : Type u} {β : Type v} {G : Graph α β}

/-- A walk in a multigraph, with the edge at every step recorded explicitly. -/
inductive Walk : α → α → Type (max u v)
  | nil (x : α) : Walk x x
  | cons {x y z : α} (e : β) (h : G.IsLink e x y) (p : Walk y z) : Walk x z
  deriving DecidableEq

namespace Walk

/-- Number of edge traversals in a walk. -/
def length : {x y : α} → G.Walk x y → ℕ
  | _, _, .nil _ => 0
  | _, _, .cons _ _ p => p.length + 1

/-- The initial vertex of a walk. -/
def start : {x y : α} → G.Walk x y → α
  | x, _, _ => x

/-- The final vertex of a walk. -/
def finish : {x y : α} → G.Walk x y → α
  | _, y, _ => y

/-- Vertices visited by a walk, in order and including both endpoints. -/
def vertices : {x y : α} → G.Walk x y → List α
  | _, _, .nil x => [x]
  | x, _, .cons _ _ p => x :: p.vertices

/-- Edge identities traversed by the walk, in order. -/
def edges : {x y : α} → G.Walk x y → List β
  | _, _, .nil _ => []
  | _, _, .cons e _ p => e :: p.edges

/-- The vertex from which each edge of a walk is traversed. -/
def tails : {x y : α} → G.Walk x y → List α
  | _, _, .nil _ => []
  | x, _, .cons _ _ p => x :: p.tails

/-- The start vertex of a walk lies on the walk. -/
@[simp] theorem start_mem_vertices {x y : α} (p : G.Walk x y) : x ∈ p.vertices := by
  induction p with
  | nil => simp [vertices]
  | cons e h p ih => simp [vertices]

/-- The finish vertex of a walk lies on the walk. -/
@[simp] theorem finish_mem_vertices {x y : α} (p : G.Walk x y) : y ∈ p.vertices := by
  induction p with
  | nil => simp [vertices]
  | cons e h p ih => simp [vertices, ih]

/-- All vertices of a walk lie in the vertex set when its start does. -/
theorem vertices_subset_vertexSet {x y : α} (p : G.Walk x y) (hx : x ∈ V(G)) :
    ∀ z ∈ p.vertices, z ∈ V(G) := by
  induction p with
  | nil z => simpa [vertices] using hx
  | cons e h p ih =>
      intro z hz
      simp only [vertices, List.mem_cons] at hz
      rcases hz with rfl | hz
      · exact h.left_mem
      · exact ih h.right_mem z hz

/-- All tails of a walk lie in the vertex set of the graph. -/
theorem tails_subset_vertexSet {x y : α} (p : G.Walk x y) :
    ∀ z ∈ p.tails, z ∈ V(G) := by
  induction p with
  | nil z => intro z hz; simp [tails] at hz
  | cons e h p ih =>
      intro z hz
      simp only [tails, List.mem_cons] at hz
      rcases hz with rfl | hz
      · exact h.left_mem
      · exact ih z hz

/-- The length of a walk is the length of its edge list. -/
theorem length_eq_edges_length {x y : α} (p : G.Walk x y) :
    p.length = p.edges.length := by
  induction p with
  | nil => rfl
  | cons e h p ih => simp [length, edges, ih]

/-- The nil walk has length zero. -/
@[simp] theorem length_nil (x : α) : (nil (G := G) x).length = 0 := rfl

/-- Consing an edge onto a walk adds one to its length. -/
@[simp] theorem length_cons {x y z : α} (e : β) (h : G.IsLink e x y)
    (p : G.Walk y z) : (cons e h p).length = p.length + 1 := rfl

/-- The nil walk has no edges. -/
@[simp] theorem edges_nil (x : α) : (nil (G := G) x).edges = [] := rfl

/-- Consing an edge onto a walk prepends it to the edge list. -/
@[simp] theorem edges_cons {x y z : α} (e : β) (h : G.IsLink e x y)
    (p : G.Walk y z) : (cons e h p).edges = e :: p.edges := rfl

/-- Concatenate two walks with a common endpoint. -/
def append : {x y z : α} → G.Walk x y → G.Walk y z → G.Walk x z
  | _, _, _, .nil _, q => q
  | _, _, _, .cons e h p, q => .cons e h (p.append q)

/-- Tails of a concatenation are the concatenated tails. -/
theorem tails_append_split {x y z : α} (p : G.Walk x y) (q : G.Walk y z) :
    (p.append q).tails = p.tails ++ q.tails := by
  induction p with
  | nil _ => simp [Graph.Walk.append, Graph.Walk.tails]
  | cons e h p ih => simp [Graph.Walk.append, Graph.Walk.tails, ih]

/-- Appending the nil walk to a walk leaves it unchanged. -/
@[simp] theorem append_nil {x y : α} (p : G.Walk x y) : p.append (Graph.Walk.nil y) = p := by
  induction p with
  | nil _ => rfl
  | cons e h p ih => simp [Graph.Walk.append, ih]

/-- Walk concatenation is associative. -/
theorem append_assoc {x y z w : α} (p : G.Walk x y) (q : G.Walk y z) (r : G.Walk z w) :
    (p.append q).append r = p.append (q.append r) := by
  induction p with
  | nil _ => rfl
  | cons e h p ih => simp [Graph.Walk.append, ih]

/-- Appending walks adds their lengths. -/
@[simp] theorem length_append {x y z : α} (p : G.Walk x y) (q : G.Walk y z) :
    (p.append q).length = p.length + q.length := by
  induction p with
  | nil => simp [append, length]
  | cons e h p ih =>
      change (p.append q).length + 1 = (p.length + 1) + q.length
      rw [ih]
      omega

/-- Appending walks concatenates their edge lists. -/
@[simp] theorem edges_append {x y z : α} (p : G.Walk x y) (q : G.Walk y z) :
    (p.append q).edges = p.edges ++ q.edges := by
  induction p with
  | nil => rfl
  | cons e h p ih => simp [append, edges, ih]

/-- Reverse a walk, reversing the incidence direction of every edge. -/
def reverse : {x y : α} → G.Walk x y → G.Walk y x
  | _, _, .nil x => .nil x
  | _, _, .cons e h p => p.reverse.append (.cons e h.symm (.nil _))

/-- Reversing a concatenation reverses the order of its two walks. -/
theorem reverse_append {x y z : α} (p : G.Walk x y) (q : G.Walk y z) :
    (p.append q).reverse = q.reverse.append p.reverse := by
  induction p with
  | nil x => simp [Graph.Walk.append, Graph.Walk.reverse]
  | cons e h p ih =>
    simp only [Graph.Walk.append, Graph.Walk.reverse, ih]
    rw [append_assoc]

/-- Reversal shifts the endpoint bookkeeping in the departure-vertex list: append the original
start to the reversed walk's tails, and the original finish becomes the first element followed by
the original tails in reverse order. -/
theorem tails_reverse_append_start {x y : α} (p : G.Walk x y) :
    p.reverse.tails ++ [x] = y :: p.tails.reverse := by
  induction p with
  | nil x => simp [Graph.Walk.reverse, Graph.Walk.tails]
  | @cons x' y' z e h p ih =>
    simp only [Graph.Walk.reverse, Graph.Walk.tails]
    rw [tails_append_split]
    simp only [Graph.Walk.tails]
    rw [ih]
    simp

/-- A closed walk and its reversal have the same tails up to permutation. -/
theorem tails_reverse_perm {x : α} (p : G.Walk x x) : p.reverse.tails.Perm p.tails := by
  have h2 : (p.reverse.tails ++ [x]).Perm (p.tails ++ [x]) := by
    rw [tails_reverse_append_start p]
    exact ((List.reverse_perm p.tails).cons x).trans (List.perm_append_singleton x p.tails).symm
  exact (List.perm_append_right_iff [x]).mp h2

/-- Reversal is an involution on walks. -/
@[simp] theorem reverse_reverse {x y : α} (p : G.Walk x y) : p.reverse.reverse = p := by
  induction p with
  | nil _ => rfl
  | cons e h p ih =>
    simp only [Graph.Walk.reverse]
    rw [reverse_append]
    simp only [Graph.Walk.reverse, Graph.Walk.append, ih]

/-- Reversing a walk reverses its edge list. -/
@[simp] theorem edges_reverse {x y : α} (p : G.Walk x y) :
    p.reverse.edges = p.edges.reverse := by
  induction p with
  | nil => rfl
  | cons e h p ih => simp [reverse, ih]

/-- Reversing a walk preserves its length. -/
@[simp] theorem length_reverse {x y : α} (p : G.Walk x y) :
    p.reverse.length = p.length := by
  induction p with
  | nil => rfl
  | cons e h p ih => simp [reverse, length_append, length, ih]

/-- A trail is a walk that does not reuse an edge identity. -/
def IsTrail {x y : α} (p : G.Walk x y) : Prop := p.edges.Nodup

/-- The set of edge identities used by a walk. -/
def edgeSupport {x y : α} (p : G.Walk x y) : Set β := {e | e ∈ p.edges}

/-- The vertices of a walk are its departure vertices together with its end. -/
theorem mem_vertices_iff_mem_tails_or_eq_end {u v : α} (q : G.Walk u v) (z : α) :
    z ∈ q.vertices ↔ z ∈ q.tails ∨ z = v := by
  induction q with
  | nil w => simp [vertices, tails]
  | cons e h q ih => simp only [vertices, tails, List.mem_cons, ih]; tauto

/-- The vertices of a concatenation are those of either walk. -/
theorem mem_vertices_append {x y z : α} (p : G.Walk x y) (q : G.Walk y z) (w : α) :
    w ∈ (p.append q).vertices ↔ w ∈ p.vertices ∨ w ∈ q.vertices := by
  induction p with
  | nil x0 =>
    simp only [Graph.Walk.append, Graph.Walk.vertices, List.mem_singleton]
    constructor
    · intro h
      exact Or.inr h
    · rintro (h | h)
      · subst h
        exact Graph.Walk.start_mem_vertices q
      · exact h
  | cons e h p ih =>
    simp only [Graph.Walk.append, Graph.Walk.vertices, List.mem_cons, ih]
    tauto

/-- Reversal preserves the set of vertices of a walk. -/
theorem mem_vertices_reverse {x y : α} (p : G.Walk x y) (w : α) :
    w ∈ p.reverse.vertices ↔ w ∈ p.vertices := by
  induction p with
  | nil x0 => rfl
  | @cons x0 y0 z e h p ih =>
    have hy : w = y0 → w ∈ p.vertices := fun hw => hw ▸ Graph.Walk.start_mem_vertices p
    rw [Graph.Walk.reverse, mem_vertices_append, ih]
    simp only [Graph.Walk.vertices, List.mem_cons, List.not_mem_nil, or_false]
    tauto

/-- A circuit is a nonempty closed trail. Loops and parallel-edge digons are allowed. -/
structure Circuit where
  base : α
  walk : G.Walk base base
  nonempty : 0 < walk.length
  trail : walk.IsTrail

/-- The set of vertices visited by a walk, including its endpoints. -/
def vertexSupport {x y : α} (p : G.Walk x y) : Set α := {z | z ∈ p.vertices}

/-- An elementary cycle is a closed nonempty trail with no repeated departure vertex.
This convention includes a loop as a one-edge cycle and a pair of parallel edges as a digon. -/
structure Cycle extends Circuit (G := G) where
  simple : walk.tails.Nodup

namespace Circuit

/-- The vertices of a circuit, with the base included: the vertex support of its walk. -/
abbrev vertexSupport (C : Graph.Walk.Circuit (G := G)) : Set α := C.walk.vertexSupport

/-- The edge identities used by a circuit. -/
def edgeSupport (C : Graph.Walk.Circuit (G := G)) : Set β := C.walk.edgeSupport

/-- The base of a circuit lies in its vertex support. -/
theorem base_mem_vertexSupport (C : Graph.Walk.Circuit (G := G)) :
    C.base ∈ C.vertexSupport :=
  Walk.start_mem_vertices C.walk

/-- The vertex support of a circuit lies in the vertex set. -/
theorem vertexSupport_subset_vertexSet (C : Graph.Walk.Circuit (G := G)) :
    C.vertexSupport ⊆ V(G) := by
  rcases C with ⟨base, walk, hpos, htrail⟩
  have hbase : base ∈ V(G) := by
    cases walk with
    | nil => simp [Walk.length] at hpos
    | cons e h p => exact h.left_mem
  intro x hx
  exact Walk.vertices_subset_vertexSet walk hbase x hx

end Circuit

namespace Cycle

/-- The vertices of a cycle: the vertex support of its walk. Since the walk is closed, the
closing base is also its first departure vertex, so this is the set of departure vertices. -/
abbrev vertexSupport (C : Graph.Walk.Cycle (G := G)) : Set α := C.walk.vertexSupport

/-- The edge identities used by a cycle. -/
def edgeSupport (C : Graph.Walk.Cycle (G := G)) : Set β := C.walk.edgeSupport

/-- The vertices of a cycle are exactly its departure vertices; the closing base is the first
departure vertex. -/
theorem vertexSupport_eq_tails (C : Graph.Walk.Cycle (G := G)) :
    C.vertexSupport = {z | z ∈ C.walk.tails} := by
  rcases C with ⟨⟨base, walk, hpos, _⟩, _⟩
  ext z
  cases walk with
  | nil => simp [Walk.length] at hpos
  | cons e h p =>
    change z ∈ (Walk.cons e h p).vertices ↔ z ∈ (Walk.cons e h p).tails
    simp only [Walk.vertices, Walk.tails, List.mem_cons, Walk.mem_vertices_iff_mem_tails_or_eq_end p z]
    tauto

/-- A departure vertex of a cycle lies in its vertex support. -/
theorem mem_vertexSupport_of_mem_tails (C : Graph.Walk.Cycle (G := G)) {z : α}
    (hz : z ∈ C.walk.tails) : z ∈ C.vertexSupport := by
  rw [vertexSupport_eq_tails]; exact hz

/-- The base of a cycle is one of its departure vertices. -/
theorem base_mem_tails (C : Graph.Walk.Cycle (G := G)) : C.base ∈ C.walk.tails := by
  have h : C.base ∈ C.vertexSupport := Circuit.base_mem_vertexSupport C.toCircuit
  rw [vertexSupport_eq_tails] at h; exact h

/-- The base of a cycle lies in its vertex support. -/
theorem base_mem_vertexSupport (C : Graph.Walk.Cycle (G := G)) :
    C.base ∈ C.vertexSupport :=
  Circuit.base_mem_vertexSupport C.toCircuit

/-- The vertex support of a cycle lies in the vertex set. -/
theorem vertexSupport_subset_vertexSet (C : Graph.Walk.Cycle (G := G)) :
    C.vertexSupport ⊆ V(G) :=
  Circuit.vertexSupport_subset_vertexSet C.toCircuit

end Cycle

end Walk

/-- A loop is an edge-identified circuit of length one. -/
def loopCircuit {x : α} {e : β} (h : G.IsLink e x x) : Graph.Walk.Circuit (G := G) where
  base := x
  walk := .cons e h (.nil x)
  nonempty := by simp [Walk.length]
  trail := by simp [Walk.IsTrail, Walk.edges]

/-- A loop also witnesses an elementary cycle. -/
def loopCycle {x : α} {e : β} (h : G.IsLink e x x) : Graph.Walk.Cycle (G := G) where
  base := x
  walk := .cons e h (.nil x)
  nonempty := by simp [Walk.length]
  trail := by simp [Walk.IsTrail, Walk.edges]
  simple := by simp [Walk.tails]

/-- Two distinct parallel edges form an edge-identified digon. -/
def parallelDigon {x y : α} {e f : β} (he : G.IsLink e x y) (hf : G.IsLink f x y)
    (hef : e ≠ f) : Graph.Walk.Circuit (G := G) where
  base := x
  walk := .cons e he (.cons f hf.symm (.nil x))
  nonempty := by simp [Walk.length]
  trail := by
    simp only [Walk.IsTrail, Walk.edges, List.nodup_cons, List.mem_singleton]
    exact ⟨hef, by simp⟩

/-- Two distinct parallel edges form an elementary digon cycle. -/
def parallelDigonCycle {x y : α} {e f : β} (he : G.IsLink e x y) (hf : G.IsLink f x y)
    (hef : e ≠ f) (hxy : x ≠ y) : Graph.Walk.Cycle (G := G) where
  base := x
  walk := .cons e he (.cons f hf.symm (.nil x))
  nonempty := by simp [Walk.length]
  trail := by
    simp only [Walk.IsTrail, Walk.edges, List.nodup_cons, List.mem_singleton]
    exact ⟨hef, by simp⟩
  simple := by simp [Walk.tails, hxy]

namespace Walk

/-- Every edge-identified walk witnesses reachability after forgetting edge identities.
Loop steps are discarded, since `SimpleGraph` is loopless by definition. -/
theorem reachable (p : G.Walk x y) (hx : x ∈ V(G)) (hy : y ∈ V(G)) :
    G.toSimpleGraph.Reachable ⟨x, hx⟩ ⟨y, hy⟩ := by
  induction p with
  | nil z => exact SimpleGraph.Reachable.rfl
  | @cons a b c e h p ih =>
      have hb : b ∈ V(G) := h.right_mem
      by_cases hab : a = b
      · subst b
        exact ih hb hy
      · have hadj : G.toSimpleGraph.Adj ⟨a, h.left_mem⟩ ⟨b, hb⟩ := by
          exact ⟨fun heq => hab (congrArg Subtype.val heq), ⟨e, h⟩⟩
        exact (hadj.reachable).trans (ih hb hy)

/-- A chosen edge identity underlying an adjacency in the simplification. -/
noncomputable def chooseAdjacentEdge {u v : V(G)}
    (h : G.toSimpleGraph.Adj u v) : β := Classical.choose h.2

/-- The chosen edge links the two adjacent vertices. -/
lemma chooseAdjacentEdge_isLink {u v : V(G)} (h : G.toSimpleGraph.Adj u v) :
    G.IsLink (chooseAdjacentEdge h) (u : α) (v : α) := Classical.choose_spec h.2

/-- A simple-graph walk in `G.toSimpleGraph` can be lifted by choosing an edge identity for
each adjacency. The result is noncomputable when parallel edges are present. -/
noncomputable def ofSimpleGraphWalk : {u v : V(G)} →
    G.toSimpleGraph.Walk u v → G.Walk (u : α) (v : α)
  | _, _, .nil => .nil _
  | _, _, .cons h p => by
      exact .cons (chooseAdjacentEdge (G := G) h)
        (chooseAdjacentEdge_isLink (G := G) h) (ofSimpleGraphWalk p)

/-- Reachability in the underlying simple graph is exactly existence of an edge-identified
multigraph walk. The equivalence deliberately forgets loops and parallel-edge multiplicity. -/
theorem nonempty_iff_reachable {x y : α} (hx : x ∈ V(G)) (hy : y ∈ V(G)) :
    Nonempty (G.Walk x y) ↔ G.toSimpleGraph.Reachable ⟨x, hx⟩ ⟨y, hy⟩ := by
  constructor
  · rintro ⟨p⟩
    exact Walk.reachable (G := G) p hx hy
  · intro h
    obtain ⟨p⟩ := h
    exact ⟨Walk.ofSimpleGraphWalk (G := G) p⟩

end Walk

namespace Walk.Cycle

variable {α β : Type*} {G : Graph α β}

/-- The reversed elementary cycle: same base, reversed walk. -/
def reverse (C : Graph.Walk.Cycle (G := G)) : Graph.Walk.Cycle (G := G) where
  base := C.base
  walk := C.walk.reverse
  nonempty := by
    rw [Graph.Walk.length_reverse]
    exact C.nonempty
  trail := by
    unfold Graph.Walk.IsTrail
    rw [Graph.Walk.edges_reverse]
    exact List.nodup_reverse.mpr C.trail
  simple := (Graph.Walk.tails_reverse_perm C.walk).nodup_iff.mpr C.simple

@[simp] theorem reverse_base (C : Graph.Walk.Cycle (G := G)) :
    C.reverse.base = C.base := rfl

@[simp] theorem reverse_walk (C : Graph.Walk.Cycle (G := G)) :
    C.reverse.walk = C.walk.reverse := rfl

theorem reverse_edges_perm (C : Graph.Walk.Cycle (G := G)) :
    C.reverse.walk.edges.Perm C.walk.edges := by
  have h : C.reverse.walk.edges = C.walk.edges.reverse :=
    Graph.Walk.edges_reverse C.walk
  rw [h]
  exact List.reverse_perm _

end Walk.Cycle

/-- A trail has odd selected degree exactly at its distinct endpoints. -/
def TrailSelectedDegreeParity : Prop :=
  ∀ {α : Type u} {β : Type v} [DecidableEq α] {G : Graph α β} {x y : α}
    (p : G.Walk x y), p.IsTrail → ∀ z : α,
    (G.selectedDegree p.edgeSupport z + (if x = z then 1 else 0) +
      (if y = z then 1 else 0)) % 2 = 0

/-- Two edge-disjoint trails with the same endpoints have even selected degree everywhere. -/
def WalkUnionEven : Prop :=
  ∀ {α : Type u} {β : Type v} [DecidableEq α] {G : Graph α β} {x y : α}
    (p q : G.Walk x y), p.IsTrail → q.IsTrail →
    Disjoint p.edgeSupport q.edgeSupport →
    ∀ z : α, Even (G.selectedDegree (p.edgeSupport ∪ q.edgeSupport) z)

theorem Walk.selectedDegree_parity : TrailSelectedDegreeParity := by
  classical
  intro α β hα G x z p
  induction p with
  | nil x =>
    intro _ w
    by_cases hx : x = w <;> simp [Walk.edgeSupport, Walk.edges, selectedDegree, hx]
  | @cons x y z e h p ih =>
    intro htrail w
    have hnodup : (e :: p.edges).Nodup := htrail
    rcases List.nodup_cons.mp hnodup with ⟨hne, htailTrail⟩
    have htail := ih htailTrail w
    have hfinite : p.edgeSupport.Finite := List.finite_toSet p.edges
    have hdisjoint : Disjoint ({e} : Set β) p.edgeSupport := by
      apply Set.disjoint_left.mpr
      intro f hf1 hf2
      have : f = e := Set.mem_singleton_iff.mp hf1
      subst f
      exact hne hf2
    have hsupport : (Walk.cons e h p).edgeSupport = {e} ∪ p.edgeSupport := by
      ext f
      simp [Walk.edgeSupport, Walk.edges]
    have hadd := selectedDegree_disjoint_union G ({e} : Set β) p.edgeSupport
      (Set.finite_singleton e) hfinite hdisjoint w
    rw [hsupport, hadd, selectedDegree_singleton_ends G h w]
    split_ifs at htail ⊢ <;> omega

theorem Walk.edgeSupport_union_selectedDegree_even : WalkUnionEven := by
  classical
  intro α β hα G x y p q hp hq hdisj w
  have hfp : p.edgeSupport.Finite := List.finite_toSet p.edges
  have hfq : q.edgeSupport.Finite := List.finite_toSet q.edges
  have hadd := selectedDegree_disjoint_union G p.edgeSupport q.edgeSupport hfp hfq hdisj w
  have hparp := Walk.selectedDegree_parity p hp w
  have hparq := Walk.selectedDegree_parity q hq w
  rw [hadd]
  have hpmod : G.selectedDegree p.edgeSupport w % 2 =
      ((if x = w then 1 else 0) + (if y = w then 1 else 0)) % 2 := by
    split_ifs at hparp ⊢ <;> omega
  have hqmod : G.selectedDegree q.edgeSupport w % 2 =
      ((if x = w then 1 else 0) + (if y = w then 1 else 0)) % 2 := by
    split_ifs at hparq ⊢ <;> omega
  rw [Nat.even_iff, Nat.add_mod, hpmod, hqmod]
  omega

end Graph
