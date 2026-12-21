module

public import SnarkBounds.DefectRatio.CC6Hexagon
public import SnarkBounds.DefectRatio.CC6OneGirth
public import SnarkBounds.CyclicConnectivity
public import Cubic.CyclicParts.NontrivialProperAtom

@[expose] public section

namespace SnarkBounds.DefectRatio

open Finset SimpleGraph Cubic.GraphData

/-- Adjacency in `graphOfEdgeFinset` from membership of an edge and distinct ends. -/
private theorem graphOfEdgeFinset_adj_of_mem {N : Nat} {E : Finset (Sym2 (Fin N))}
    {u v : Fin N} (hne : u ≠ v) (h : s(u, v) ∈ E) : (graphOfEdgeFinset E).Adj u v :=
  ⟨hne, Or.inl h⟩

private theorem graphOfEdgeFinset_mono {N : Nat} {E E' : Finset (Sym2 (Fin N))}
    (hEE : E ⊆ E') {u v : Fin N} (huv : (graphOfEdgeFinset E).Adj u v) :
    (graphOfEdgeFinset E').Adj u v := by
  rcases huv with ⟨hne, h | h⟩
  · exact ⟨hne, Or.inl (hEE h)⟩
  · exact ⟨hne, Or.inr (hEE h)⟩

private theorem p6EdgesFinset_subset_closed : p6EdgesFinset ⊆ cc6ClosedPoleEdgesFinset .P := by
  intro x hx
  rw [p6EdgesFinset_eq_map, List.mem_toFinset, List.mem_map] at hx
  obtain ⟨e, he, rfl⟩ := hx
  exact List.mem_toFinset.mpr (List.mem_map.mpr ⟨e, List.mem_append_left _ he, rfl⟩)

private theorem n6EdgesFinset_subset_closed : n6EdgesFinset ⊆ cc6ClosedPoleEdgesFinset .N := by
  intro x hx
  rw [n6EdgesFinset_eq_map, List.mem_toFinset, List.mem_map] at hx
  obtain ⟨e, he, rfl⟩ := hx
  exact List.mem_toFinset.mpr (List.mem_map.mpr ⟨e, List.mem_append_left _ he, rfl⟩)

/-- The pole graph is a subgraph of the closed pole graph (pole links plus seams). -/
theorem cc6PoleGraph_adj_to_closed (L : CC6Letter) {u v : Fin (cc6PoleSize L)}
    (huv : (cc6PoleGraph L).Adj u v) : (cc6ClosedPoleGraph L).Adj u v := by
  cases L
  · exact graphOfEdgeFinset_mono p6EdgesFinset_subset_closed huv
  · exact graphOfEdgeFinset_mono n6EdgesFinset_subset_closed huv

/-- The three seam edges of the closed pole graph are the junction edges of one block. -/
theorem cc6_seam_mem (L : CC6Letter) (l : Fin 3) :
    s(cc6Right L l, cc6Left L l) ∈ cc6ClosedPoleEdgesFinset L := by
  cases L <;> fin_cases l <;> decide +kernel

theorem cc6_seam_ne (L : CC6Letter) (l : Fin 3) : cc6Right L l ≠ cc6Left L l := by
  cases L <;> fin_cases l <;> decide

/-- The unique block map of a one-letter word into its closed pole. -/
def cc6OneVert (W : Fin 1 → CC6Letter) (x : CC6WordVertex W) : Fin (cc6PoleSize (W 0)) :=
  Fin.cast (congrArg (fun j => cc6PoleSize (W j)) (Subsingleton.elim x.1 0)) x.2

theorem cc6OneVert_val (W : Fin 1 → CC6Letter) (x : CC6WordVertex W) :
    (cc6OneVert W x).val = x.2.val := rfl

theorem cc6OneVert_injective (W : Fin 1 → CC6Letter) : Function.Injective (cc6OneVert W) := by
  rintro ⟨i, u⟩ ⟨j, v⟩ h
  obtain rfl : i = j := Subsingleton.elim _ _
  have h' := congrArg Fin.val h
  rw [cc6OneVert_val, cc6OneVert_val] at h'
  exact Sigma.ext rfl (heq_of_eq (Fin.ext h'))

/-- For one letter, every edge of `G(W)` is an edge of the closed pole graph. -/
theorem cc6OneVert_adj (W : Fin 1 → CC6Letter) {x y : CC6WordVertex W}
    (hxy : (cc6WordGraph W).Adj x y) :
    (cc6ClosedPoleGraph (W 0)).Adj (cc6OneVert W x) (cc6OneVert W y) := by
  rw [cc6WordGraph_adj_iff] at hxy
  rcases hxy with ⟨e, hadj⟩ | ⟨i, lane, ⟨hx, hy⟩ | ⟨hy, hx⟩⟩
  · obtain ⟨i, u⟩ := x
    obtain ⟨j, v⟩ := y
    obtain rfl : i = 0 := Subsingleton.elim _ _
    obtain rfl : j = 0 := Subsingleton.elim _ _
    exact cc6PoleGraph_adj_to_closed (W 0) hadj
  · subst hx hy
    obtain rfl : i = 0 := Subsingleton.elim _ _
    exact graphOfEdgeFinset_adj_of_mem (cc6_seam_ne (W 0) lane) (cc6_seam_mem (W 0) lane)
  · subst hx hy
    obtain rfl : i = 0 := Subsingleton.elim _ _
    exact graphOfEdgeFinset_adj_of_mem (cc6_seam_ne (W 0) lane).symm
      (by rw [Sym2.eq_swap]; exact cc6_seam_mem (W 0) lane)

/-- For one letter, every cycle of `G(W)` has length at least six (`k = 1`). -/
theorem cc6_cycle_length_ge_six_one (W : Fin 1 → CC6Letter) {v : CC6WordVertex W}
    (p : (cc6WordGraph W).Walk v v) (hp : p.IsCycle) : 6 ≤ p.length := by
  let f : cc6WordGraph W →g cc6ClosedPoleGraph (W 0) :=
    ⟨cc6OneVert W, fun h => cc6OneVert_adj W h⟩
  have hq : (p.map f).IsCycle := (Walk.isCycle_map_iff_of_injective (cc6OneVert_injective W)).mpr hp
  have h := cc6ClosedPole_no_short_cycle (W 0) (p.map f) hq
  rwa [Walk.length_map] at h

/-- A seam edge of the closed pole graph is one of the three junction pairs. -/
private theorem cc6_seam_edge (L : CC6Letter) (e : Nat × Nat) (he : e ∈ cc6ClosureSeamEdges L) :
    ∃ l : Fin 3, s(Fin.ofNat (cc6PoleSize L) e.1, Fin.ofNat (cc6PoleSize L) e.2) =
      s(cc6Right L l, cc6Left L l) := by
  cases L <;> simp only [cc6ClosureSeamEdges, List.mem_cons, List.mem_nil_iff, or_false] at he <;>
    rcases he with rfl | rfl | rfl <;>
    first
      | exact ⟨0, by decide⟩
      | exact ⟨1, by decide⟩
      | exact ⟨2, by decide⟩

private theorem closed_mem_cases (L : CC6Letter) (x y : Fin (cc6PoleSize L))
    (hxy : s(x, y) ∈ cc6ClosedPoleEdgesFinset L) (hne : x ≠ y) :
    (cc6PoleGraph L).Adj x y ∨ ∃ l : Fin 3, s(x, y) = s(cc6Right L l, cc6Left L l) := by
  obtain ⟨e, he, hse⟩ := List.mem_map.mp (List.mem_toFinset.mp hxy)
  cases L
  · rcases List.mem_append.mp he with he | he
    · refine Or.inl (graphOfEdgeFinset_adj_of_mem (E := p6EdgesFinset) hne ?_)
      rw [p6EdgesFinset_eq_map]
      exact List.mem_toFinset.mpr (List.mem_map.mpr ⟨e, he, hse⟩)
    · obtain ⟨l, hl⟩ := cc6_seam_edge .P e he
      exact Or.inr ⟨l, hse.symm.trans hl⟩
  · rcases List.mem_append.mp he with he | he
    · refine Or.inl (graphOfEdgeFinset_adj_of_mem (E := n6EdgesFinset) hne ?_)
      rw [n6EdgesFinset_eq_map]
      exact List.mem_toFinset.mpr (List.mem_map.mpr ⟨e, he, hse⟩)
    · obtain ⟨l, hl⟩ := cc6_seam_edge .N e he
      exact Or.inr ⟨l, hse.symm.trans hl⟩

private theorem closed_adj_cases (L : CC6Letter) {u v : Fin (cc6PoleSize L)}
    (h : (cc6ClosedPoleGraph L).Adj u v) :
    (cc6PoleGraph L).Adj u v ∨ ∃ l : Fin 3, s(u, v) = s(cc6Right L l, cc6Left L l) := by
  rcases h with ⟨hne, hm | hm⟩
  · exact closed_mem_cases L u v hm hne
  · rcases closed_mem_cases L v u hm hne.symm with h' | ⟨l, hl⟩
    · exact Or.inl h'.symm
    · exact Or.inr ⟨l, by rw [Sym2.eq_swap]; exact hl⟩

private theorem cc6OneVert_eq_iff (W : Fin 1 → CC6Letter) (x : CC6WordVertex W)
    (c : Fin (cc6PoleSize (W 0))) (h : cc6OneVert W x = c) : x = ⟨0, c⟩ := by
  obtain ⟨i, a⟩ := x
  obtain rfl : i = 0 := Subsingleton.elim _ _
  have h' : (cc6OneVert W ⟨0, a⟩).val = c.val := congrArg Fin.val h
  rw [cc6OneVert_val] at h'
  exact Sigma.ext rfl (heq_of_eq (Fin.ext h'))

/-- For one letter, the adjacency of `G(W)` is exactly that of the closed pole graph under
the vertex map `cc6OneVert`. -/
theorem cc6OneVert_adj_iff (W : Fin 1 → CC6Letter) (x y : CC6WordVertex W) :
    (cc6WordGraph W).Adj x y ↔ (cc6ClosedPoleGraph (W 0)).Adj (cc6OneVert W x) (cc6OneVert W y) := by
  refine ⟨cc6OneVert_adj W, fun h => ?_⟩
  obtain ⟨i, a⟩ := x
  obtain ⟨j, b⟩ := y
  obtain rfl : i = 0 := Subsingleton.elim _ _
  obtain rfl : j = 0 := Subsingleton.elim _ _
  rw [cc6WordGraph_adj_iff]
  unfold cc6InternalRel cc6JunctionRel
  rcases closed_adj_cases (W 0) h with hpole | ⟨l, hl⟩
  · exact Or.inl ⟨rfl, hpole⟩
  · right
    rcases Sym2.eq_iff.mp hl with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact ⟨0, l, Or.inl ⟨cc6OneVert_eq_iff W ⟨0, a⟩ _ h1,
        (cc6OneVert_eq_iff W ⟨0, b⟩ _ h2).trans rfl⟩⟩
    · exact ⟨0, l, Or.inr ⟨cc6OneVert_eq_iff W ⟨0, b⟩ _ h2,
        (cc6OneVert_eq_iff W ⟨0, a⟩ _ h1).trans rfl⟩⟩

/-- Exact girth `6` of `G(W)`, given the lower bound for `k >= 2` as a hypothesis. -/
theorem cc6_egirth_eq_six_of {k : Nat} [NeZero k] (W : Fin k → CC6Letter)
    (hlong : 2 ≤ k → ∀ {v : CC6WordVertex W} (p : (cc6WordGraph W).Walk v v),
      p.IsCycle → 6 ≤ p.length) :
    (cc6WordGraph W).egirth = 6 := by
  apply le_antisymm
  · obtain ⟨v, p, hp, hl⟩ := cc6Word_has_hexagon W
    have h := hp.egirth_le_length
    rw [hl] at h
    exact_mod_cast h
  · rw [SimpleGraph.le_egirth]
    intro v p hp
    have h6 : 6 ≤ p.length := by
      rcases Nat.lt_or_ge k 2 with hk | hk
      · have hk1 : k = 1 := by have := NeZero.pos k; omega
        subst hk1
        exact cc6_cycle_length_ge_six_one W p hp
      · exact hlong hk p hp
    exact_mod_cast h6

/-- Every cyclic shore of `G(W)` has at least six vertices, once its egirth is six. -/
theorem cc6_card_ge_six_of_cyclicShore {k : Nat} [NeZero k] (W : Fin k → CC6Letter)
    (hE : (cc6WordGraph W).egirth = 6) {S : Finset (CC6WordVertex W)}
    (hS : cyclicShore (cc6WordGraph W) S) : 6 ≤ S.card :=
  SimpleGraph.girth_le_card_of_cyclicShore (g := 6) (by rw [hE]; rfl) hS

/-- Interior hexagon of a pole: a cycle of length six inside `cc6InteriorYSet`. -/
theorem cc6Pole_interior_hexagon (L : CC6Letter) :
    ∃ v, ∃ p : (cc6PoleGraph L).Walk v v, p.IsCycle ∧
      ∀ x ∈ p.support, x ∈ cc6InteriorYSet L := by
  cases L
  · exact ⟨_, p6YHexagon 2, p6YHexagon_isCycle 2, by decide +kernel⟩
  · exact ⟨_, n6YHexagon 1, n6YHexagon_isCycle 1, by decide +kernel⟩

/-- Exterior hexagon of a pole: a cycle of length six avoiding `cc6InteriorYSet`. -/
theorem cc6Pole_exterior_hexagon (L : CC6Letter) :
    ∃ v, ∃ p : (cc6PoleGraph L).Walk v v, p.IsCycle ∧
      ∀ x ∈ p.support, x ∉ cc6InteriorYSet L := by
  cases L
  · exact ⟨_, p6YHexagon 0, p6YHexagon_isCycle 0, by decide +kernel⟩
  · exact ⟨_, n6YHexagon 0, n6YHexagon_isCycle 0, by decide +kernel⟩

/-- The block-`j` copy of the pole, as an embedding into `G(W)`. -/
def cc6BlockEmb {k : Nat} (W : Fin k → CC6Letter) (j : Fin k) :
    Fin (cc6PoleSize (W j)) ↪ CC6WordVertex W where
  toFun v := ⟨j, v⟩
  inj' _ _ h := eq_of_heq (Sigma.mk.inj_iff.mp h).2

/-- The block-`j` copy of the pole, as a graph homomorphism into `G(W)`. -/
def cc6BlockHom {k : Nat} [NeZero k] (W : Fin k → CC6Letter) (j : Fin k) :
    cc6PoleGraph (W j) →g cc6WordGraph W where
  toFun := cc6BlockEmb W j
  map_rel' hab := (cc6WordGraph_adj_iff W _ _).mpr (Or.inl ⟨rfl, hab⟩)

/-- The lifted interior copy of block `j`: the candidate cyclic shore. -/
def cc6BlockInterior {k : Nat} (W : Fin k → CC6Letter) (j : Fin k) : Finset (CC6WordVertex W) :=
  (cc6InteriorYSet (W j)).map (cc6BlockEmb W j)

theorem cc6BlockEmb_mem_iff {k : Nat} (W : Fin k → CC6Letter) (j : Fin k)
    (b : Fin (cc6PoleSize (W j))) :
    cc6BlockEmb W j b ∈ cc6BlockInterior W j ↔ b ∈ cc6InteriorYSet (W j) := by
  unfold cc6BlockInterior
  constructor
  · intro h
    obtain ⟨a, ha, hab⟩ := Finset.mem_map.mp h
    rw [(cc6BlockEmb W j).injective hab] at ha
    exact ha
  · intro h
    exact Finset.mem_map_of_mem _ h

/-- A cycle with support in `X` is a cyclic shore certificate. -/
private theorem cyclicShore_of_cycle_support {V : Type*} (G : SimpleGraph V) (X : Finset V)
    {v : V} (p : G.Walk v v) (hp : p.IsCycle) (hX : ∀ x ∈ p.support, x ∈ X) :
    cyclicShore G X := by
  have hX' : ∀ x ∈ p.support, x ∈ (X : Set V) := fun x hx => Finset.mem_coe.mpr (hX x hx)
  refine SnarkBounds.cyclicShore_of_induced_cycle G X (p.induce (X : Set V) hX') ?_
  refine (Walk.isCycle_map_iff_of_injective (f := (Embedding.induce (G := G) (X : Set V)).toHom)
    (Embedding.induce (G := G) (X : Set V)).injective).mp ?_
  rw [Walk.map_induce]
  exact hp

/-- Core edge lemma: an edge leaving an interior vertex of block `j` stays in block `j`
and is a pole edge (junction edges avoid the interior by the terminal avoidance). -/
private theorem cc6_interior_adj {k : Nat} [NeZero k] (W : Fin k → CC6Letter) (j : Fin k)
    {a : Fin (cc6PoleSize (W j))} (ha : a ∈ cc6InteriorYSet (W j)) {y : CC6WordVertex W}
    (hy : (cc6WordGraph W).Adj ⟨j, a⟩ y) :
    ∃ b, y = ⟨j, b⟩ ∧ (cc6PoleGraph (W j)).Adj a b := by
  rw [cc6WordGraph_adj_iff] at hy
  rcases hy with ⟨e, hadj⟩ | ⟨i, lane, ⟨hx, _⟩ | ⟨_, hx⟩⟩
  · obtain ⟨j', b⟩ := y
    obtain rfl : j = j' := e
    exact ⟨b, rfl, hadj⟩
  · obtain ⟨rfl, hH⟩ := Sigma.mk.inj_iff.mp hx
    rw [eq_of_heq hH] at ha
    exact ((cc6InteriorY_avoids_terminals _ lane).2 ha).elim
  · obtain ⟨hij, hH⟩ := Sigma.mk.inj_iff.mp hx
    subst hij
    rw [eq_of_heq hH] at ha
    exact ((cc6InteriorY_avoids_terminals _ _).1 ha).elim

/-- Lift of a boundary edge of the pole to the word graph and back. -/
private theorem cc6_cross_lift {k : Nat} [NeZero k] (W : Fin k → CC6Letter) (j : Fin k)
    {u w : CC6WordVertex W} (hu : u ∈ cc6BlockInterior W j) (hw : w ∉ cc6BlockInterior W j)
    (hadj : (cc6WordGraph W).Adj u w) :
    ∃ a ∈ cc6InteriorYSet (W j), ∃ b ∉ cc6InteriorYSet (W j),
      (cc6PoleGraph (W j)).Adj a b ∧ cc6BlockEmb W j a = u ∧ cc6BlockEmb W j b = w := by
  obtain ⟨a, ha, rfl⟩ := Finset.mem_map.mp hu
  obtain ⟨b, rfl, hab⟩ := cc6_interior_adj W j ha hadj
  have hb : b ∉ cc6InteriorYSet (W j) := fun h => hw ((cc6BlockEmb_mem_iff W j b).mpr h)
  exact ⟨a, ha, b, hb, hab, rfl, rfl⟩

private theorem mem_edgeBoundary_iff' {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (X : Finset V) (e : Sym2 V) :
    e ∈ G.edgeBoundary X ↔ e ∈ G.edgeFinset ∧ ∃ u ∈ X, ∃ w ∉ X, e = s(u, w) := by
  simp only [SimpleGraph.edgeBoundary, Finset.mem_filter]

/-- The edge boundary of the lifted interior copy of block `j` is the image of the pole
boundary, so it has six edges. -/
theorem cc6_block_boundary_card {k : Nat} [NeZero k] (W : Fin k → CC6Letter) (j : Fin k) :
    ((cc6WordGraph W).edgeBoundary (cc6BlockInterior W j)).card = 6 := by
  rw [← cc6InteriorY_boundary_card (W j)]
  symm
  refine Finset.card_nbij (fun e => Sym2.map (cc6BlockEmb W j) e) ?_ ?_ ?_
  · intro e he
    obtain ⟨hE, u, hu, w, hw, rfl⟩ := (mem_edgeBoundary_iff' _ _ _).mp (Finset.mem_coe.mp he)
    have hadj : (cc6PoleGraph (W j)).Adj u w := by simpa [SimpleGraph.mem_edgeFinset] using hE
    refine Finset.mem_coe.mpr ((mem_edgeBoundary_iff' _ _ _).mpr ⟨?_, cc6BlockEmb W j u,
      Finset.mem_map_of_mem _ hu, cc6BlockEmb W j w, fun h => hw ((cc6BlockEmb_mem_iff W j w).mp h),
      rfl⟩)
    have hw' : (cc6WordGraph W).Adj (cc6BlockEmb W j u) (cc6BlockEmb W j w) :=
      (cc6BlockHom W j).map_rel hadj
    simp only [Sym2.map_mk, SimpleGraph.mem_edgeFinset, mem_edgeSet]
    exact hw'
  · intro e _ e' _ h
    exact Sym2.map.injective (cc6BlockEmb W j).injective h
  · intro e he
    obtain ⟨hE, u, hu, w, hw, hxy⟩ := (mem_edgeBoundary_iff' _ _ _).mp (Finset.mem_coe.mp he)
    subst hxy
    have hadj : (cc6WordGraph W).Adj u w := by simpa [SimpleGraph.mem_edgeFinset] using hE
    obtain ⟨a, ha, b, hb, hab, rfl, rfl⟩ := cc6_cross_lift W j hu hw hadj
    exact ⟨s(a, b), Finset.mem_coe.mpr ((mem_edgeBoundary_iff' _ _ _).mpr ⟨
      by simpa [SimpleGraph.mem_edgeFinset] using hab, a, ha, b, hb, rfl⟩), rfl⟩

/-- Exactness witness for `G(W)`: a cyclic cut of size six, with the interior copy of block
`0` as one shore and a hexagon of another copy of the same block on the other shore. -/
theorem cc6_exists_cyclicCut_six {k : Nat} [NeZero k] (W : Fin k → CC6Letter) :
    ∃ S : Finset (CC6WordVertex W), (cc6WordGraph W).IsCyclicCut S ∧
      ((cc6WordGraph W).edgeBoundary S).card = 6 := by
  let j : Fin k := ⟨0, NeZero.pos k⟩
  obtain ⟨v, p, hp, hpI⟩ := cc6Pole_interior_hexagon (W j)
  obtain ⟨w, q, hq, hqI⟩ := cc6Pole_exterior_hexagon (W j)
  have hv : cc6BlockEmb W j v ∈ cc6BlockInterior W j :=
    (cc6BlockEmb_mem_iff W j v).mpr (hpI v p.start_mem_support)
  have hw : cc6BlockEmb W j w ∈ univ \ cc6BlockInterior W j :=
    Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,
      fun h => hqI w q.start_mem_support ((cc6BlockEmb_mem_iff W j w).mp h)⟩
  refine ⟨cc6BlockInterior W j, ⟨⟨_, hv⟩, ⟨_, hw⟩, ?_, ?_⟩, cc6_block_boundary_card W j⟩
  · refine cyclicShore_of_cycle_support _ _ (p.map (cc6BlockHom W j))
      ((Walk.isCycle_map_iff_of_injective (f := cc6BlockHom W j)
        (cc6BlockEmb W j).injective).mpr hp) ?_
    intro x hx
    rw [Walk.support_map, List.mem_map] at hx
    obtain ⟨a, ha, rfl⟩ := hx
    exact (cc6BlockEmb_mem_iff W j a).mpr (hpI a ha)
  · refine cyclicShore_of_cycle_support _ _ (q.map (cc6BlockHom W j))
      ((Walk.isCycle_map_iff_of_injective (f := cc6BlockHom W j)
        (cc6BlockEmb W j).injective).mpr hq) ?_
    intro x hx
    rw [Walk.support_map, List.mem_map] at hx
    obtain ⟨a, ha, rfl⟩ := hx
    exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,
      fun h => hqI a ha ((cc6BlockEmb_mem_iff W j a).mp h)⟩

end SnarkBounds.DefectRatio
