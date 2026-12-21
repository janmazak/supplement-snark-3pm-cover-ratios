module

public import SnarkBounds.FourPoleClosure
public import Cubic.Basic

@[expose] public section


/-!
# Fibres of a circular composition of four-poles

Generic facts about the fibre `{(i, v) | v}` over one position `i` of a circular word of four-poles.
They give the two upper bounds in the exact statement `lem:cc4-structure` (cyclic connectivity
exactly four and girth exactly five):

* a cycle of the pole at position `i` is a cycle of the circular composition, so it bounds the girth;
* a cycle of the pole at position `i` lies in every vertex set that contains the fibre at `i`, so it
  makes that set (and its complement, if it contains a fibre) cyclic;
* the boundary of one whole fibre lies in the two junctions at that position and at its predecessor,
  so it has at most four edges.
-/

namespace SnarkBounds

open SimpleGraph Finset

universe u v

variable {Letter : Type v}

/-- The pole at position `i` embedded into the circular composition, as a graph homomorphism. -/
def fourPoleFiberHom (Q : Letter -> FourPole) {n : Nat} [NeZero n] (W : Fin n -> Letter)
    (i : Fin n) :
    (Q (W i)).graph →g fourPoleCircularGraph Q W where
  toFun a := ⟨i, a⟩
  map_rel' := by
    intro a b hab
    show (fourPoleCircularGraph Q W).Adj ⟨i, a⟩ ⟨i, b⟩
    unfold fourPoleCircularGraph
    rw [SimpleGraph.fromRel_adj]
    refine ⟨fun h => (Q (W i)).graph.ne_of_adj hab (eq_of_heq (PSigma.ext_iff.mp h).2), ?_⟩
    exact Or.inl (Or.inl ⟨rfl, hab⟩)

theorem fourPoleFiberHom_injective (Q : Letter -> FourPole) {n : Nat} [NeZero n]
    (W : Fin n -> Letter) (i : Fin n) :
    Function.Injective (fourPoleFiberHom Q W i) := by
  intro a b h
  have h' : (⟨i, a⟩ : FourPoleWordVertex Q W) = ⟨i, b⟩ := h
  exact eq_of_heq (PSigma.ext_iff.mp h').2

/-- A cycle of the pole at position `i` is a cycle of the circular composition, so the girth of the
composition is at most its length. -/
theorem fourPole_girth_le_of_fiber_cycle (Q : Letter -> FourPole) {n : Nat} [NeZero n]
    (W : Fin n -> Letter) (i : Fin n) {a : (Q (W i)).Vertex}
    (w : (Q (W i)).graph.Walk a a) (hw : w.IsCycle) :
    (fourPoleCircularGraph Q W).girth ≤ w.length := by
  have hmap : (w.map (fourPoleFiberHom Q W i)).IsCycle :=
    (Walk.isCycle_map_iff_of_injective (fourPoleFiberHom_injective Q W i)).mpr hw
  have h := SimpleGraph.Walk.IsCycle.girth_le_length hmap
  simpa using h

/-- A cycle of the pole at position `i` makes every vertex set containing that fibre cyclic. -/
theorem cyclicShore_of_fiber_cycle (Q : Letter -> FourPole) {n : Nat} [NeZero n]
    (W : Fin n -> Letter) (i : Fin n) {a : (Q (W i)).Vertex}
    (w : (Q (W i)).graph.Walk a a) (hw : w.IsCycle)
    (Y : Finset (FourPoleWordVertex Q W))
    (hY : ∀ x : (Q (W i)).Vertex, (⟨i, x⟩ : FourPoleWordVertex Q W) ∈ Y) :
    SimpleGraph.cyclicShore (fourPoleCircularGraph Q W) Y := by
  intro hac
  let f : (Q (W i)).graph →g (fourPoleCircularGraph Q W).induce (Y : Set (FourPoleWordVertex Q W)) :=
    { toFun := fun x => ⟨⟨i, x⟩, by simpa using hY x⟩
      map_rel' := fun {x y} hxy => (fourPoleFiberHom Q W i).map_rel hxy }
  have hinj : Function.Injective f := by
    intro x y h
    have h' : (⟨i, x⟩ : FourPoleWordVertex Q W) = ⟨i, y⟩ := congrArg Subtype.val h
    exact fourPoleFiberHom_injective Q W i h'
  exact hac (w.map f) ((Walk.isCycle_map_iff_of_injective hinj).mpr hw)

/-- Junction edges with one end in fibre `i` and the other outside it lie in the two junctions at
`i` and at its predecessor. -/
theorem fourPoleJunction_mem_of_rel_of_fiber {Q : Letter -> FourPole} {n : Nat} [NeZero n]
    {W : Fin n -> Letter} {i : Fin n} {x y : FourPoleWordVertex Q W}
    (hx : x.1 = i) (hy : y.1 ≠ i) (hJ : fourPoleJunctionRel Q W x y) :
    s(x, y) ∈ fourPoleJunction Q W i ∪ fourPoleJunction Q W (fourPoleClosure_finPrev n i) := by
  obtain ⟨j, lane, h⟩ := hJ
  rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · dsimp only at hx
    subst hx
    apply Finset.mem_union_left
    exact Finset.mem_image.2 ⟨lane, Finset.mem_univ _, rfl⟩
  · dsimp only at hx hy
    subst hx
    apply Finset.mem_union_right
    rw [fourPoleClosure_finPrev_finNext, Sym2.eq_swap]
    exact Finset.mem_image.2 ⟨lane, Finset.mem_univ _, rfl⟩

theorem fourPoleJunctionRel_symm {Q : Letter -> FourPole} {n : Nat} [NeZero n]
    {W : Fin n -> Letter} {x y : FourPoleWordVertex Q W}
    (h : fourPoleJunctionRel Q W x y) : fourPoleJunctionRel Q W y x := by
  obtain ⟨j, lane, hj⟩ := h
  exact ⟨j, lane, hj.symm⟩

/-- The boundary of the fibre at position `i` lies in the two junctions at `i` and at its
predecessor. -/
theorem fourPole_fiber_boundary_subset (Q : Letter -> FourPole) {n : Nat} [NeZero n]
    (W : Fin n -> Letter) (i : Fin n) :
    SimpleGraph.edgeBoundary (fourPoleCircularGraph Q W) (fourPolePositionFiber Q W i) ⊆
      fourPoleJunction Q W i ∪ fourPoleJunction Q W (fourPoleClosure_finPrev n i) := by
  intro e he
  simp only [SimpleGraph.edgeBoundary, Finset.mem_filter] at he
  obtain ⟨he_edge, u, hu, w, hw, rfl⟩ := he
  simp only [fourPolePositionFiber, Finset.mem_filter, Finset.mem_univ, true_and] at hu hw
  have hadj : (fourPoleCircularGraph Q W).Adj u w :=
    by simpa using SimpleGraph.mem_edgeFinset.mp he_edge
  unfold fourPoleCircularGraph at hadj
  rw [SimpleGraph.fromRel_adj] at hadj
  obtain ⟨_, hr⟩ := hadj
  rcases hr with hr | hr
  · unfold fourPoleCircularRel at hr
    rcases hr with hint | hjun
    · unfold fourPoleInternalRel at hint
      obtain ⟨h, _⟩ := hint
      exact absurd (h.symm.trans hu) hw
    · exact fourPoleJunction_mem_of_rel_of_fiber hu hw hjun
  · unfold fourPoleCircularRel at hr
    rcases hr with hint | hjun
    · unfold fourPoleInternalRel at hint
      obtain ⟨h, _⟩ := hint
      exact absurd (h.trans hu) hw
    · exact fourPoleJunction_mem_of_rel_of_fiber hu hw (fourPoleJunctionRel_symm hjun)

/-- The fibre at one position is incident with at most four boundary edges. -/
theorem fourPole_fiber_boundary_card_le (Q : Letter -> FourPole) {n : Nat} [NeZero n]
    (W : Fin n -> Letter) (i : Fin n) :
    (SimpleGraph.edgeBoundary (fourPoleCircularGraph Q W) (fourPolePositionFiber Q W i)).card ≤ 4 := by
  have hsub := Finset.card_le_card (fourPole_fiber_boundary_subset Q W i)
  have hunion := Finset.card_union_le (fourPoleJunction Q W i)
    (fourPoleJunction Q W (fourPoleClosure_finPrev n i))
  have hjunc : ∀ j : Fin n, (fourPoleJunction Q W j).card ≤ 2 := by
    intro j
    exact le_trans Finset.card_image_le (by simp)
  have h1 := hjunc i
  have h2 := hjunc (fourPoleClosure_finPrev n i)
  omega

end SnarkBounds
