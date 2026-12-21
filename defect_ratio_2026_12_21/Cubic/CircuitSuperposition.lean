module

public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Data.Fin.Basic
public import Mathlib.Algebra.Order.Ring.Nat

@[expose] public section

/-!
# Circuit superposition

A distinguished directed circuit `C` of a base graph, with one replacement per circuit
vertex and one proper superedge per circuit edge. Each circuit vertex is replaced by a
supervertex, each circuit edge by one copy of a proper `(3,3)` superedge `Y` whose left
connectors attach to the preceding supervertex and whose right connectors attach to the
following one (lanes `0,1` join consecutive fibres, connector `2` meets a supervertex).
All other base vertices and edges are retained.

The constructor `circuitSuperposition` is a `SimpleGraph` built by `SimpleGraph.fromRel`.
The lemmas at the end classify the neighbourhoods of retained base vertices and of
supervertices, which is the input of cubicity proofs.

The circular successor and predecessor on `Fin n` are `circuitNext` and `circuitPrev`.
-/

namespace Cubic.CircuitSuperposition

open SimpleGraph Finset

/-- Circular successor of a position on a circuit of length `n`. -/
def circuitNext (n : ℕ) [NeZero n] (i : Fin n) : Fin n :=
  ⟨(i.val + 1) % n, Nat.mod_lt _ (NeZero.pos n)⟩

/-- Circular predecessor of a position on a circuit of length `n`. -/
def circuitPrev (n : ℕ) [NeZero n] (i : Fin n) : Fin n :=
  ⟨(i.val + n - 1) % n, Nat.mod_lt _ (NeZero.pos n)⟩

lemma val_circuitNext (n : ℕ) [NeZero n] (i : Fin n) :
    (circuitNext n i).val = if i.val + 1 < n then i.val + 1 else 0 := by
  have hi := i.isLt
  unfold circuitNext
  dsimp only
  split_ifs with h
  · exact Nat.mod_eq_of_lt h
  · have h' : i.val + 1 = n := by omega
    rw [h', Nat.mod_self]

lemma val_circuitPrev (n : ℕ) [NeZero n] (i : Fin n) :
    (circuitPrev n i).val = if i.val = 0 then n - 1 else i.val - 1 := by
  have hi := i.isLt
  have hn := NeZero.pos n
  unfold circuitPrev
  dsimp only
  split_ifs with h
  · rw [show i.val + n - 1 = n - 1 by omega, Nat.mod_eq_of_lt (by omega)]
  · rw [show i.val + n - 1 = (i.val - 1) + n by omega, Nat.add_mod_right,
      Nat.mod_eq_of_lt (by omega)]

lemma circuitNext_circuitPrev (n : ℕ) [NeZero n] (i : Fin n) :
    circuitNext n (circuitPrev n i) = i := by
  have hi := i.isLt
  have hn := NeZero.pos n
  apply Fin.ext
  rw [val_circuitNext, val_circuitPrev]
  by_cases h0 : i.val = 0
  · rw [ite_eq_left h0, ite_eq_right (show ¬ (n - 1 + 1 < n) by omega)]
    omega
  · rw [ite_eq_right h0, ite_eq_left (show i.val - 1 + 1 < n by omega)]
    omega

lemma circuitPrev_circuitNext (n : ℕ) [NeZero n] (i : Fin n) :
    circuitPrev n (circuitNext n i) = i := by
  have hi := i.isLt
  have hn := NeZero.pos n
  apply Fin.ext
  rw [val_circuitPrev, val_circuitNext]
  by_cases h1 : i.val + 1 < n
  · rw [ite_eq_left h1, ite_eq_right (show ¬ (i.val + 1 = 0) by omega)]
    omega
  · rw [ite_eq_right h1, ite_eq_left (rfl : (0 : ℕ) = 0)]
    omega

lemma circuitPrev_ne_self (n : ℕ) [NeZero n] (hn2 : 2 ≤ n) (i : Fin n) :
    circuitPrev n i ≠ i := by
  intro h
  have hv := congrArg Fin.val h
  rw [val_circuitPrev] at hv
  have hi := i.isLt
  by_cases h0 : i.val = 0
  · rw [ite_eq_left h0] at hv
    omega
  · rw [ite_eq_right h0] at hv
    omega

universe u v

/-- Incidence data for a distinguished directed circuit. -/
structure CircuitData where
  BaseVertex : Type u
  baseFintype : Fintype BaseVertex
  baseDecidableEq : DecidableEq BaseVertex
  baseGraph : SimpleGraph BaseVertex
  baseDecidableAdj : DecidableRel baseGraph.Adj
  length : Nat
  length_pos : 0 < length
  circuitVertex : Fin length -> BaseVertex
  circuitVertex_injective : Function.Injective circuitVertex
  circuitAdj : ∀ i, baseGraph.Adj (circuitVertex i)
    (circuitVertex (@circuitNext length ⟨Nat.ne_of_gt length_pos⟩ i))

attribute [instance] CircuitData.baseFintype CircuitData.baseDecidableEq
  CircuitData.baseDecidableAdj

instance (D : CircuitData) : NeZero D.length := ⟨Nat.ne_of_gt D.length_pos⟩

/-- A proper `(3,3)` superedge with ordered connectors. -/
structure ProperSuperedge where
  Vertex : Type v
  vertexFintype : Fintype Vertex
  vertexDecidableEq : DecidableEq Vertex
  graph : SimpleGraph Vertex
  graphDecidableAdj : DecidableRel graph.Adj
  left : Fin 3 -> Vertex
  right : Fin 3 -> Vertex

attribute [instance] ProperSuperedge.vertexFintype
  ProperSuperedge.vertexDecidableEq ProperSuperedge.graphDecidableAdj

abbrev OffCircuitVertex (D : CircuitData) :=
  {z : D.BaseVertex // ∀ i, z ≠ D.circuitVertex i}

/-- Retained base vertices, replacement supervertices, and one proper
superedge fiber for each circuit edge. -/
abbrev CircuitSuperpositionVertex (D : CircuitData) (Y : ProperSuperedge) :=
  Sum (OffCircuitVertex D) (Sum (Fin D.length) (Fin D.length × Y.Vertex))

noncomputable def circuitBaseImage (D : CircuitData) (Y : ProperSuperedge)
    (z : D.BaseVertex) : CircuitSuperpositionVertex D Y :=
  if h : ∃ i, z = D.circuitVertex i then
    Sum.inr (Sum.inl (Classical.choose h))
  else Sum.inl ⟨z, fun i hi => h ⟨i, hi⟩⟩

def isDistinguishedCircuitEdge (D : CircuitData)
    (e : Sym2 D.BaseVertex) : Prop :=
  ∃ i, e = s(D.circuitVertex i,
    D.circuitVertex (circuitNext D.length i))

noncomputable def circuitSuperpositionRel (D : CircuitData)
    (Y : ProperSuperedge)
    (a b : CircuitSuperpositionVertex D Y) : Prop :=
  (∃ u v, D.baseGraph.Adj u v ∧
      ¬isDistinguishedCircuitEdge D s(u, v) ∧
      ((a = circuitBaseImage D Y u ∧ b = circuitBaseImage D Y v) ∨
       (b = circuitBaseImage D Y u ∧ a = circuitBaseImage D Y v))) ∨
  (∃ i u v, Y.graph.Adj u v ∧
      ((a = Sum.inr (Sum.inr ⟨i, u⟩) ∧
        b = Sum.inr (Sum.inr ⟨i, v⟩)) ∨
       (b = Sum.inr (Sum.inr ⟨i, u⟩) ∧
        a = Sum.inr (Sum.inr ⟨i, v⟩)))) ∨
  (∃ i,
    let j := circuitNext D.length i
    (∃ lane : Fin 2,
      (a = Sum.inr (Sum.inr ⟨i, Y.right lane.castSucc⟩) ∧
        b = Sum.inr (Sum.inr ⟨j, Y.left lane.castSucc⟩)) ∨
      (b = Sum.inr (Sum.inr ⟨i, Y.right lane.castSucc⟩) ∧
        a = Sum.inr (Sum.inr ⟨j, Y.left lane.castSucc⟩))) ∨
    (a = Sum.inr (Sum.inr ⟨i, Y.right 2⟩) ∧
      b = Sum.inr (Sum.inl j)) ∨
    (b = Sum.inr (Sum.inr ⟨i, Y.right 2⟩) ∧
      a = Sum.inr (Sum.inl j)) ∨
    (a = Sum.inr (Sum.inr ⟨j, Y.left 2⟩) ∧
      b = Sum.inr (Sum.inl j)) ∨
    (b = Sum.inr (Sum.inr ⟨j, Y.left 2⟩) ∧
      a = Sum.inr (Sum.inl j)))

noncomputable def circuitSuperposition (D : CircuitData)
    (Y : ProperSuperedge) : SimpleGraph (CircuitSuperpositionVertex D Y) :=
  SimpleGraph.fromRel (circuitSuperpositionRel D Y)

noncomputable instance circuitSuperpositionDecidableAdj
    (D : CircuitData) (Y : ProperSuperedge) :
    DecidableRel (circuitSuperposition D Y).Adj := Classical.decRel _

/-! Basic constructor plumbing.  These lemmas expose the three sources of
edges in a superposition, so downstream incidence proofs can split locally
without unfolding the large relation repeatedly. -/

abbrev circuitSuperpositionSupervertex (D : CircuitData) (Y : ProperSuperedge)
    (i : Fin D.length) : CircuitSuperpositionVertex D Y :=
  Sum.inr (Sum.inl i)

abbrev circuitSuperpositionFiberVertex (D : CircuitData) (Y : ProperSuperedge)
    (i : Fin D.length) (u : Y.Vertex) : CircuitSuperpositionVertex D Y :=
  Sum.inr (Sum.inr ⟨i, u⟩)

lemma circuitBaseImage_of_off (D : CircuitData) (Y : ProperSuperedge)
    (z : OffCircuitVertex D) :
    circuitBaseImage D Y z.1 = Sum.inl z := by
  classical
  dsimp [circuitBaseImage]
  rw [dite_eq_right]
  intro h
  obtain ⟨i, hi⟩ := h
  exact z.2 i hi

lemma circuitBaseImage_of_circuit (D : CircuitData) (Y : ProperSuperedge)
    (i : Fin D.length) :
    circuitBaseImage D Y (D.circuitVertex i) = circuitSuperpositionSupervertex D Y i := by
  classical
  dsimp [circuitBaseImage, circuitSuperpositionSupervertex]
  rw [dite_eq_left ⟨i, rfl⟩]
  simp only [Sum.inr.injEq, Sum.inl.injEq]
  apply D.circuitVertex_injective
  exact (Classical.choose_spec
    (p := fun j : Fin D.length => D.circuitVertex i = D.circuitVertex j)
    ⟨i, rfl⟩).symm

lemma circuitSuperposition_adj_cases
    (D : CircuitData) (Y : ProperSuperedge)
    (a b : CircuitSuperpositionVertex D Y)
    (h : (circuitSuperposition D Y).Adj a b) :
    a ≠ b ∧ (circuitSuperpositionRel D Y a b ∨
      circuitSuperpositionRel D Y b a) := by
  rw [circuitSuperposition, SimpleGraph.fromRel_adj] at h
  exact h

lemma circuitSuperposition_adj_of_base
    (D : CircuitData) (Y : ProperSuperedge)
    (u v : D.BaseVertex) (hAdj : D.baseGraph.Adj u v)
    (hNot : ¬isDistinguishedCircuitEdge D s(u, v))
    (hneq : circuitBaseImage D Y u ≠ circuitBaseImage D Y v) :
    (circuitSuperposition D Y).Adj (circuitBaseImage D Y u)
      (circuitBaseImage D Y v) := by
  rw [circuitSuperposition, SimpleGraph.fromRel_adj]
  refine ⟨hneq, ?_⟩
  show circuitSuperpositionRel D Y (circuitBaseImage D Y u)
    (circuitBaseImage D Y v) ∨ _
  exact Or.inl (Or.inl ⟨u, v, hAdj, hNot, Or.inl ⟨rfl, rfl⟩⟩)

lemma circuitSuperposition_adj_of_fiber
    (D : CircuitData) (Y : ProperSuperedge)
    (i : Fin D.length) (u v : Y.Vertex) (hAdj : Y.graph.Adj u v) :
    (circuitSuperposition D Y).Adj
      (circuitSuperpositionFiberVertex D Y i u)
      (circuitSuperpositionFiberVertex D Y i v) := by
  rw [circuitSuperposition, SimpleGraph.fromRel_adj]
  refine ⟨?_, ?_⟩
  · intro heq
    apply hAdj.ne
    have hp : (⟨i, u⟩ : Fin D.length × Y.Vertex) = ⟨i, v⟩ := by
      simpa [circuitSuperpositionFiberVertex] using heq
    exact congrArg Prod.snd hp
  · show circuitSuperpositionRel D Y
      (circuitSuperpositionFiberVertex D Y i u)
      (circuitSuperpositionFiberVertex D Y i v) ∨ _
    exact Or.inl (Or.inr (Or.inl ⟨i, u, v, hAdj, Or.inl ⟨rfl, rfl⟩⟩))

lemma circuitSuperposition_adj_of_lane
    (D : CircuitData) (Y : ProperSuperedge)
    (i : Fin D.length) (lane : Fin 2)
    (hneq : circuitSuperpositionFiberVertex D Y i (Y.right lane.castSucc) ≠
      circuitSuperpositionFiberVertex D Y (circuitNext D.length i) (Y.left lane.castSucc)) :
    (circuitSuperposition D Y).Adj
      (circuitSuperpositionFiberVertex D Y i (Y.right lane.castSucc))
      (circuitSuperpositionFiberVertex D Y (circuitNext D.length i)
        (Y.left lane.castSucc)) := by
  rw [circuitSuperposition, SimpleGraph.fromRel_adj]
  refine ⟨hneq, ?_⟩
  show circuitSuperpositionRel D Y _ _ ∨ _
  exact Or.inl (Or.inr (Or.inr ⟨i, Or.inl ⟨lane, Or.inl ⟨rfl, rfl⟩⟩⟩))

lemma circuitSuperposition_adj_of_right_connector
    (D : CircuitData) (Y : ProperSuperedge) (i : Fin D.length)
    (hneq : circuitSuperpositionFiberVertex D Y i (Y.right 2) ≠
      circuitSuperpositionSupervertex D Y (circuitNext D.length i)) :
    (circuitSuperposition D Y).Adj
      (circuitSuperpositionFiberVertex D Y i (Y.right 2))
      (circuitSuperpositionSupervertex D Y (circuitNext D.length i)) := by
  rw [circuitSuperposition, SimpleGraph.fromRel_adj]
  refine ⟨hneq, ?_⟩
  show circuitSuperpositionRel D Y _ _ ∨ _
  exact Or.inl (Or.inr (Or.inr ⟨i, Or.inr (Or.inl ⟨rfl, rfl⟩)⟩))

lemma circuitSuperposition_adj_of_left_connector
    (D : CircuitData) (Y : ProperSuperedge) (i : Fin D.length)
    (hneq : circuitSuperpositionFiberVertex D Y (circuitNext D.length i) (Y.left 2) ≠
      circuitSuperpositionSupervertex D Y (circuitNext D.length i)) :
    (circuitSuperposition D Y).Adj
      (circuitSuperpositionFiberVertex D Y (circuitNext D.length i) (Y.left 2))
      (circuitSuperpositionSupervertex D Y (circuitNext D.length i)) := by
  rw [circuitSuperposition, SimpleGraph.fromRel_adj]
  refine ⟨hneq, ?_⟩
  show circuitSuperpositionRel D Y _ _ ∨ _
  exact Or.inl (Or.inr (Or.inr ⟨i,
    Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)))⟩))

/- Every orientation disjunct of the relation lists both endpoint orders, so
the relation is symmetric as a packaged proposition.  Downstream crossing-edge
proofs use this to normalize adjacency to one argument order. -/
lemma circuitSuperpositionRel_symm (D : CircuitData) (Y : ProperSuperedge)
    (a b : CircuitSuperpositionVertex D Y)
    (h : circuitSuperpositionRel D Y a b) :
    circuitSuperpositionRel D Y b a := by
  rcases h with h1 | h2 | h3
  · obtain ⟨u, v, hAdj, hNot, orient⟩ := h1
    exact Or.inl ⟨u, v, hAdj, hNot, orient.symm⟩
  · obtain ⟨i, u, v, hAdj, orient⟩ := h2
    exact Or.inr (Or.inl ⟨i, u, v, hAdj, orient.symm⟩)
  · obtain ⟨i, hconn⟩ := h3
    refine Or.inr (Or.inr ⟨i, ?_⟩)
    dsimp only at hconn ⊢
    rcases hconn with hlane | hR1 | hR2 | hL1 | hL2
    · obtain ⟨lane, hlor⟩ := hlane
      exact Or.inl ⟨lane, hlor.symm⟩
    · exact Or.inr (Or.inr (Or.inl hR1))
    · exact Or.inr (Or.inl hR2)
    · exact Or.inr (Or.inr (Or.inr (Or.inr hL1)))
    · exact Or.inr (Or.inr (Or.inr (Or.inl hL2)))

/-- A retained base vertex is never a fiber vertex, because
`circuitBaseImage` always returns a supervertex or an off-circuit vertex. -/
lemma circuitBaseImage_ne_fiberVertex (D : CircuitData) (Y : ProperSuperedge)
    (z : D.BaseVertex) (i : Fin D.length) (u : Y.Vertex) :
    circuitBaseImage D Y z ≠ circuitSuperpositionFiberVertex D Y i u := by
  dsimp [circuitBaseImage, circuitSuperpositionFiberVertex]
  split
  · simp [Sum.inl_ne_inr]
  · simp [Sum.inl_ne_inr]

lemma fiberVertex_snd_inj {D : CircuitData} {Y : ProperSuperedge}
    {i : Fin D.length} {u v : Y.Vertex} (h : circuitSuperpositionFiberVertex D Y i u =
      circuitSuperpositionFiberVertex D Y i v) :
    u = v := by
  dsimp [circuitSuperpositionFiberVertex] at h
  exact congrArg Prod.snd (Sum.inr.inj (Sum.inr.inj h))

lemma fiberVertex_fst_inj {D : CircuitData} {Y : ProperSuperedge}
    {i j : Fin D.length} {u v : Y.Vertex}
    (h : circuitSuperpositionFiberVertex D Y i u =
      circuitSuperpositionFiberVertex D Y j v) :
    i = j := by
  dsimp [circuitSuperpositionFiberVertex] at h
  exact congrArg Prod.fst (Sum.inr.inj (Sum.inr.inj h))

lemma fiber_ne_supervertex {D : CircuitData} {Y : ProperSuperedge}
    {i : Fin D.length} {u : Y.Vertex} {j : Fin D.length} :
    circuitSuperpositionFiberVertex D Y i u ≠ circuitSuperpositionSupervertex D Y j := by
  dsimp [circuitSuperpositionFiberVertex, circuitSuperpositionSupervertex]
  intro heq
  exact Sum.inl_ne_inr (Sum.inr.inj heq).symm

/-- Equality of two fiber vertices determines both the circuit position and
the local proper-superedge vertex. -/
lemma fiberVertex_injective {D : CircuitData} {Y : ProperSuperedge}
    {i j : Fin D.length} {u v : Y.Vertex}
    (h : circuitSuperpositionFiberVertex D Y i u =
      circuitSuperpositionFiberVertex D Y j v) :
    i = j ∧ u = v := by
  have hij : i = j := fiberVertex_fst_inj h
  subst j
  exact ⟨rfl, fiberVertex_snd_inj h⟩

/-- A proper-superedge edge remains an edge after embedding it in any fiber
of the circuit superposition. -/
lemma circuitSuperposition_fiber_edge_mem
    {D : CircuitData} {Y : ProperSuperedge}
    (i : Fin D.length) (e : Sym2 Y.Vertex)
    (he : e ∈ Y.graph.edgeFinset) :
    Sym2.map (fun u => circuitSuperpositionFiberVertex D Y i u) e ∈
      (circuitSuperposition D Y).edgeFinset := by
  induction e using Sym2.ind with
  | h u v =>
    rw [Sym2.map_mk]
    exact SimpleGraph.mem_edgeFinset.mpr
      (circuitSuperposition_adj_of_fiber D Y i u v (SimpleGraph.mem_edgeFinset.mp he))

lemma fiberSnd_eq {D : CircuitData} {Y : ProperSuperedge}
    {i j : Fin D.length} {u v : Y.Vertex}
    (h : circuitSuperpositionFiberVertex D Y i u = Sum.inr (Sum.inr (j, v))) :
    u = v := by
  dsimp [circuitSuperpositionFiberVertex] at h
  exact congrArg Prod.snd (Sum.inr.inj (Sum.inr.inj h))

lemma fiberFst_eq {D : CircuitData} {Y : ProperSuperedge}
    {i j : Fin D.length} {u v : Y.Vertex}
    (h : circuitSuperpositionFiberVertex D Y i u = Sum.inr (Sum.inr (j, v))) :
    i = j := by
  dsimp [circuitSuperpositionFiberVertex] at h
  exact congrArg Prod.fst (Sum.inr.inj (Sum.inr.inj h))

lemma baseImage_ne_fiber {D : CircuitData} {Y : ProperSuperedge}
    {z : D.BaseVertex} {i : Fin D.length} {u : Y.Vertex} :
    circuitBaseImage D Y z ≠ circuitSuperpositionFiberVertex D Y i u :=
  circuitBaseImage_ne_fiberVertex D Y z i u

lemma circuitBaseImage_injective (D : CircuitData) (Y : ProperSuperedge) :
    Function.Injective (circuitBaseImage D Y) := by
  intro u v h
  dsimp [circuitBaseImage] at h
  by_cases hu : ∃ i, u = D.circuitVertex i <;> by_cases hv : ∃ j, v = D.circuitVertex j
  · rw [dite_eq_left hu, dite_eq_left hv] at h
    have heq : Classical.choose hu = Classical.choose hv :=
      Sum.inl.inj (Sum.inr.inj h)
    have h1 := Classical.choose_spec hu
    have h2 := Classical.choose_spec hv
    rw [heq] at h1
    exact h1.trans h2.symm
  · rw [dite_eq_left hu, dite_eq_right hv] at h
    cases h
  · rw [dite_eq_right hu, dite_eq_left hv] at h
    cases h
  · rw [dite_eq_right hu, dite_eq_right hv] at h
    exact congrArg Subtype.val (Sum.inl.inj h)

lemma circuitBaseImage_eq_off_iff (D : CircuitData) (Y : ProperSuperedge)
    (u : D.BaseVertex) (z : OffCircuitVertex D) :
    circuitBaseImage D Y u = Sum.inl z ↔ u = z.1 := by
  constructor
  · intro h
    have hinj := circuitBaseImage_injective D Y
    have hz : circuitBaseImage D Y z.1 = Sum.inl z := circuitBaseImage_of_off D Y z
    rw [← hz] at h
    exact hinj h
  · rintro rfl
    exact circuitBaseImage_of_off D Y z

lemma circuitBaseImage_eq_supervertex_iff (D : CircuitData) (Y : ProperSuperedge)
    (u : D.BaseVertex) (i : Fin D.length) :
    circuitBaseImage D Y u = circuitSuperpositionSupervertex D Y i ↔ u = D.circuitVertex i := by
  constructor
  · intro h
    dsimp [circuitBaseImage, circuitSuperpositionSupervertex] at h
    by_cases hex : ∃ j, u = D.circuitVertex j
    · rw [dite_eq_left hex] at h
      have heq : Classical.choose hex = i := Sum.inl.inj (Sum.inr.inj h)
      have hspec := Classical.choose_spec hex
      rw [heq] at hspec
      exact hspec
    · rw [dite_eq_right hex] at h
      cases h
  · rintro rfl
    exact circuitBaseImage_of_circuit D Y i

lemma not_isDistinguishedCircuitEdge_of_off (D : CircuitData)
    (z : OffCircuitVertex D) (v : D.BaseVertex) :
    ¬isDistinguishedCircuitEdge D s(z.1, v) := by
  intro h
  obtain ⟨k, hk⟩ := h
  rw [Sym2.eq_iff] at hk
  rcases hk with ⟨h1, -⟩ | ⟨h1, -⟩
  · exact z.2 k h1
  · exact z.2 (circuitNext D.length k) h1

lemma circuitSuperposition_neighbor_classification_off
    (D : CircuitData) (Y : ProperSuperedge)
    (z : OffCircuitVertex D)
    (n1 n2 n3 : D.BaseVertex)
    (hn12 : n1 ≠ n2) (hn13 : n1 ≠ n3) (hn23 : n2 ≠ n3)
    (hAdj : ∀ v, D.baseGraph.Adj z.1 v ↔ v = n1 ∨ v = n2 ∨ v = n3) :
    ∃ a b c : CircuitSuperpositionVertex D Y,
      a ≠ b ∧ a ≠ c ∧ b ≠ c ∧
      ∀ w, w ∈ (circuitSuperposition D Y).neighborFinset (Sum.inl z) ↔
        w = a ∨ w = b ∨ w = c := by
  have hinj := circuitBaseImage_injective D Y
  have hbase_off : circuitBaseImage D Y z.1 = Sum.inl z := circuitBaseImage_of_off D Y z
  refine ⟨circuitBaseImage D Y n1, circuitBaseImage D Y n2, circuitBaseImage D Y n3,
    fun h => hn12 (hinj h), fun h => hn13 (hinj h), fun h => hn23 (hinj h), ?_⟩
  intro w
  rw [SimpleGraph.mem_neighborFinset]
  constructor
  · intro h
    have hcases := circuitSuperposition_adj_cases D Y (Sum.inl z) w h
    have hrel : circuitSuperpositionRel D Y (Sum.inl z) w := by
      rcases hcases.2 with h1 | h2
      · exact h1
      · exact circuitSuperpositionRel_symm D Y w (Sum.inl z) h2
    rcases hrel with hbase | hint | hconn
    · obtain ⟨u, v, hAdjuv, -, horient⟩ := hbase
      rcases horient with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · have hu : u = z.1 := (circuitBaseImage_eq_off_iff D Y u z).mp h1.symm
        subst hu
        have hv : v = n1 ∨ v = n2 ∨ v = n3 := (hAdj v).mp hAdjuv
        rcases hv with rfl | rfl | rfl
        · exact Or.inl h2
        · exact Or.inr (Or.inl h2)
        · exact Or.inr (Or.inr h2)
      · have hv : v = z.1 := (circuitBaseImage_eq_off_iff D Y v z).mp h2.symm
        subst hv
        have hu : u = n1 ∨ u = n2 ∨ u = n3 := (hAdj u).mp hAdjuv.symm
        rcases hu with rfl | rfl | rfl
        · exact Or.inl h1
        · exact Or.inr (Or.inl h1)
        · exact Or.inr (Or.inr h1)
    · obtain ⟨i, u, v, -, horient⟩ := hint
      rcases horient with ⟨h1, -⟩ | ⟨-, h1⟩
      · cases h1
      · cases h1
    · obtain ⟨i, hconn⟩ := hconn
      dsimp only at hconn
      rcases hconn with hlane | hR1 | hR2 | hL1 | hL2
      · obtain ⟨lane, (⟨h1, -⟩ | ⟨-, h1⟩)⟩ := hlane <;> cases h1
      · rcases hR1 with ⟨h1, -⟩; cases h1
      · rcases hR2 with ⟨-, h1⟩; cases h1
      · rcases hL1 with ⟨h1, -⟩; cases h1
      · rcases hL2 with ⟨-, h1⟩; cases h1
  · rintro (rfl | rfl | rfl)
    · have hA : D.baseGraph.Adj z.1 n1 := (hAdj n1).mpr (Or.inl rfl)
      have hneq : circuitBaseImage D Y z.1 ≠ circuitBaseImage D Y n1 :=
        fun heq => hA.ne (hinj heq)
      rw [← hbase_off]
      exact circuitSuperposition_adj_of_base D Y z.1 n1 hA
        (not_isDistinguishedCircuitEdge_of_off D z n1) hneq
    · have hA : D.baseGraph.Adj z.1 n2 := (hAdj n2).mpr (Or.inr (Or.inl rfl))
      have hneq : circuitBaseImage D Y z.1 ≠ circuitBaseImage D Y n2 :=
        fun heq => hA.ne (hinj heq)
      rw [← hbase_off]
      exact circuitSuperposition_adj_of_base D Y z.1 n2 hA
        (not_isDistinguishedCircuitEdge_of_off D z n2) hneq
    · have hA : D.baseGraph.Adj z.1 n3 := (hAdj n3).mpr (Or.inr (Or.inr rfl))
      have hneq : circuitBaseImage D Y z.1 ≠ circuitBaseImage D Y n3 :=
        fun heq => hA.ne (hinj heq)
      rw [← hbase_off]
      exact circuitSuperposition_adj_of_base D Y z.1 n3 hA
        (not_isDistinguishedCircuitEdge_of_off D z n3) hneq

lemma circuitSuperposition_neighbor_classification_supervertex
    (D : CircuitData) (Y : ProperSuperedge)
    (hlen2 : 2 ≤ D.length)
    (i : Fin D.length)
    (baseNeighbor : D.BaseVertex)
    (hAdjBase : D.baseGraph.Adj (D.circuitVertex i) baseNeighbor)
    (hNotDist : ¬isDistinguishedCircuitEdge D s(D.circuitVertex i, baseNeighbor))
    (hBaseUnique : ∀ v, D.baseGraph.Adj (D.circuitVertex i) v ∧ ¬isDistinguishedCircuitEdge D s(D.circuitVertex i, v) ↔ v = baseNeighbor) :
    ∃ a b c : CircuitSuperpositionVertex D Y,
      a ≠ b ∧ a ≠ c ∧ b ≠ c ∧
      ∀ w, w ∈ (circuitSuperposition D Y).neighborFinset
        (circuitSuperpositionSupervertex D Y i) ↔
        w = a ∨ w = b ∨ w = c := by
  have hinj := circuitBaseImage_injective D Y
  have hbase_super : circuitBaseImage D Y (D.circuitVertex i) =
      circuitSuperpositionSupervertex D Y i := circuitBaseImage_of_circuit D Y i
  have hnext_prev : circuitNext D.length (circuitPrev D.length i) = i := by
    exact circuitNext_circuitPrev D.length i
  have hprev_ne : circuitPrev D.length i ≠ i := circuitPrev_ne_self D.length hlen2 i
  refine ⟨circuitSuperpositionFiberVertex D Y (circuitPrev D.length i) (Y.right 2),
          circuitSuperpositionFiberVertex D Y i (Y.left 2),
          circuitBaseImage D Y baseNeighbor,
          fun heq => hprev_ne (fiberVertex_fst_inj heq),
          fun heq => baseImage_ne_fiber heq.symm,
          fun heq => baseImage_ne_fiber heq.symm,
          ?_⟩
  intro w
  rw [SimpleGraph.mem_neighborFinset]
  constructor
  · intro h
    have hcases := circuitSuperposition_adj_cases D Y (circuitSuperpositionSupervertex D Y i) w h
    have hrel : circuitSuperpositionRel D Y (circuitSuperpositionSupervertex D Y i) w := by
      rcases hcases.2 with h1 | h2
      · exact h1
      · exact circuitSuperpositionRel_symm D Y w (circuitSuperpositionSupervertex D Y i) h2
    rcases hrel with hbase | hint | hconn
    · obtain ⟨u, v, hAdjuv, hnotdist, horient⟩ := hbase
      rcases horient with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · have hu : u = D.circuitVertex i :=
          (circuitBaseImage_eq_supervertex_iff D Y u i).mp h1.symm
        subst hu
        have hv : v = baseNeighbor := (hBaseUnique v).mp ⟨hAdjuv, hnotdist⟩
        subst hv
        exact Or.inr (Or.inr h2)
      · have hv : v = D.circuitVertex i :=
          (circuitBaseImage_eq_supervertex_iff D Y v i).mp h2.symm
        subst hv
        rw [Sym2.eq_swap] at hnotdist
        have hu : u = baseNeighbor := (hBaseUnique u).mp ⟨hAdjuv.symm, hnotdist⟩
        subst hu
        exact Or.inr (Or.inr h1)
    · obtain ⟨i', u, v, -, horient⟩ := hint
      rcases horient with ⟨h1, -⟩ | ⟨-, h1⟩
      · cases h1
      · cases h1
    · obtain ⟨i', hconn⟩ := hconn
      dsimp only at hconn
      rcases hconn with hlane | hR1 | hR2 | hL1 | hL2
      · obtain ⟨lane, (⟨h1, -⟩ | ⟨-, h1⟩)⟩ := hlane <;> cases h1
      · rcases hR1 with ⟨h1, -⟩; cases h1
      · rcases hR2 with ⟨h1, h2⟩
        have hfn : circuitNext D.length i' = i := by
          have h2' : Sum.inr (Sum.inl i) = Sum.inr (Sum.inl (circuitNext D.length i')) := h2
          exact (Sum.inl.inj (Sum.inr.inj h2')).symm
        have hi' : i' = circuitPrev D.length i := by
          rw [← hfn, circuitPrev_circuitNext]
        subst hi'
        exact Or.inl h1
      · rcases hL1 with ⟨h1, -⟩; cases h1
      · rcases hL2 with ⟨h1, h2⟩
        have hfn : circuitNext D.length i' = i := by
          have h2' : Sum.inr (Sum.inl i) = Sum.inr (Sum.inl (circuitNext D.length i')) := h2
          exact (Sum.inl.inj (Sum.inr.inj h2')).symm
        subst hfn
        exact Or.inr (Or.inl h1)
  · rintro (rfl | rfl | rfl)
    · have hadj := circuitSuperposition_adj_of_right_connector D Y (circuitPrev D.length i)
        fiber_ne_supervertex
      rw [hnext_prev] at hadj
      exact hadj.symm
    · have hadj := circuitSuperposition_adj_of_left_connector D Y (circuitPrev D.length i)
        fiber_ne_supervertex
      rw [hnext_prev] at hadj
      exact hadj.symm
    · have hneq : circuitBaseImage D Y (D.circuitVertex i) ≠ circuitBaseImage D Y baseNeighbor :=
        fun heq => hAdjBase.ne (hinj heq)
      rw [← hbase_super]
      exact circuitSuperposition_adj_of_base D Y (D.circuitVertex i) baseNeighbor
        hAdjBase hNotDist hneq


end Cubic.CircuitSuperposition
