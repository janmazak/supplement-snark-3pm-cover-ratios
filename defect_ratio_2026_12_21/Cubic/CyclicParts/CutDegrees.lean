module
public import Cubic.CyclicParts.ThreadGraph
public import Cubic.CyclicParts.Basic

@[expose] public section

/-!
# Degrees and boundary counts for independent cuts in cubic graphs

Let `G` be a finite simple cubic graph and `P` a vertex set whose edge boundary is
independent (pairwise vertex-disjoint edges). Then every vertex of `P` has at most one
neighbour outside `P`, hence inner degree at least two in `G[P]`; and the vertices of `P`
of inner degree exactly two are in bijection with the boundary edges, so their number
equals the size of the edge boundary.
-/

namespace SimpleGraph

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- Neighbours of `v` inside `P` are the `P`-members of the neighbour finset. -/
theorem filter_neighborFinset_eq_innerNbrs (P : Finset V) (v : V) :
    (G.neighborFinset v).filter (fun w => w ∈ P) = innerNbrs G P v := by
  ext w
  constructor
  · intro h
    have h' := Finset.mem_filter.mp h
    exact (mem_innerNbrs G).mpr
      ⟨(G.mem_neighborFinset _ _).mp h'.1, h'.2⟩
  · intro h
    have h' := (mem_innerNbrs G).mp h
    exact Finset.mem_filter.mpr
      ⟨(G.mem_neighborFinset _ _).mpr h'.1, h'.2⟩

/-- Inner degree in a cubic graph is at most three. -/
theorem innerDeg_le_three_of_cubic (hC : IsCubic G) (P : Finset V) (v : V) :
    innerDeg G P v ≤ 3 := by
  have hle : ((G.neighborFinset v).filter (fun w => w ∈ P)).card ≤
      (G.neighborFinset v).card :=
    Finset.card_le_card fun x hx => (Finset.mem_filter.mp hx).1
  rw [G.card_neighborFinset_eq_degree, hC v] at hle
  rw [filter_neighborFinset_eq_innerNbrs G P v] at hle
  exact hle

/-- Two boundary edges sharing a vertex coincide, when the boundary is independent. -/
theorem edgeBoundary_eq_of_mem_of_independent {P : Finset V}
    (hind : IndependentEdges (edgeBoundary G P)) {e f : Sym2 V}
    (he : e ∈ edgeBoundary G P) (hf : f ∈ edgeBoundary G P) {v : V}
    (hve : v ∈ e) (hvf : v ∈ f) : e = f := by
  by_contra hne
  exact hind e he f hf hne v hve hvf

/-- A vertex of `P` has at most one neighbour outside `P`, when the boundary is
independent: two outside neighbours would give two boundary edges sharing the vertex. -/
theorem card_outside_neighborFinset_le_one_of_independent {P : Finset V}
    (hind : IndependentEdges (edgeBoundary G P)) {v : V} (hv : v ∈ P) :
    ((G.neighborFinset v).filter (fun w => w ∉ P)).card ≤ 1 := by
  rw [Finset.card_le_one]
  intro a ha b hb
  rw [Finset.mem_filter] at ha hb
  have hadj_a : G.Adj v a := (G.mem_neighborFinset _ _).mp ha.1
  have hadj_b : G.Adj v b := (G.mem_neighborFinset _ _).mp hb.1
  have hea : s(v, a) ∈ edgeBoundary G P :=
    (mem_edgeBoundary_mk G P v a).mpr ⟨hadj_a, Or.inl ⟨hv, ha.2⟩⟩
  have heb : s(v, b) ∈ edgeBoundary G P :=
    (mem_edgeBoundary_mk G P v b).mpr ⟨hadj_b, Or.inl ⟨hv, hb.2⟩⟩
  have heq : s(v, a) = s(v, b) :=
    edgeBoundary_eq_of_mem_of_independent G hind hea heb
      (Sym2.mem_mk_left v a) (Sym2.mem_mk_left v b)
  rcases Sym2.eq_iff.mp heq with ⟨_, h⟩ | ⟨h1, h2⟩
  · exact h
  · exact h2.trans h1

/-- Inner degree plus the number of outside neighbours is three in a cubic graph. -/
theorem innerDeg_add_card_outside_eq_three (hC : IsCubic G) (P : Finset V) (v : V) :
    innerDeg G P v + ((G.neighborFinset v).filter (fun w => w ∉ P)).card = 3 := by
  classical
  have hsplit := Finset.card_filter_add_card_filter_not
    (s := G.neighborFinset v) (fun w => w ∈ P)
  rw [G.card_neighborFinset_eq_degree, hC v] at hsplit
  have hb : ((G.neighborFinset v).filter (fun w => w ∈ P)).card = innerDeg G P v := by
    rw [filter_neighborFinset_eq_innerNbrs G P v]
    rfl
  rw [← hb]
  exact hsplit

/-- Every vertex of `P` has inner degree at least two, when `G` is cubic and the boundary
of `P` is independent: at most one of the three incident edges can leave `P`. -/
theorem cut_innerDeg_ge_two (hC : IsCubic G) {P : Finset V}
    (hind : IndependentEdges (edgeBoundary G P)) {v : V} (hv : v ∈ P) :
    2 ≤ innerDeg G P v := by
  have h3 := innerDeg_add_card_outside_eq_three G hC P v
  have h1 := card_outside_neighborFinset_le_one_of_independent G hind hv
  omega

/-- A vertex of `P` has inner degree two exactly when it has a neighbour outside `P`. -/
theorem innerDeg_eq_two_iff_exists_outside_nbr (hC : IsCubic G) {P : Finset V}
    (hind : IndependentEdges (edgeBoundary G P)) {v : V} (hv : v ∈ P) :
    innerDeg G P v = 2 ↔ ∃ w, G.Adj v w ∧ w ∉ P := by
  have h1 := card_outside_neighborFinset_le_one_of_independent G hind hv
  have h3 := innerDeg_add_card_outside_eq_three G hC P v
  constructor
  · intro h2
    have hcard : ((G.neighborFinset v).filter (fun w => w ∉ P)).card = 1 := by omega
    obtain ⟨w, hw⟩ := Finset.card_eq_one.mp hcard
    have hmem : w ∈ (G.neighborFinset v).filter (fun w => w ∉ P) := by
      rw [hw]
      exact Finset.mem_singleton_self w
    rw [Finset.mem_filter] at hmem
    exact ⟨w, (G.mem_neighborFinset _ _).mp hmem.1, hmem.2⟩
  · rintro ⟨w, hadj, hwP⟩
    have hmem : w ∈ (G.neighborFinset v).filter (fun w => w ∉ P) :=
      Finset.mem_filter.mpr ⟨(G.mem_neighborFinset _ _).mpr hadj, hwP⟩
    have hpos : 0 < ((G.neighborFinset v).filter (fun w => w ∉ P)).card :=
      Finset.card_pos.mpr ⟨w, hmem⟩
    omega

/-- The vertices of `P` of inner degree two are as many as the boundary edges: each
boundary edge has exactly one end in `P`, and distinct boundary edges have distinct ends
in `P` by independence. -/
theorem cut_degree_two_count (hC : IsCubic G) {P : Finset V}
    (hind : IndependentEdges (edgeBoundary G P)) :
    (P.filter (fun v => innerDeg G P v = 2)).card = (edgeBoundary G P).card := by
  have hchar : ∀ v ∈ P.filter (fun v => innerDeg G P v = 2),
      ∃ w, G.Adj v w ∧ w ∉ P := by
    intro v hv
    obtain ⟨hvP, hdeg⟩ := Finset.mem_filter.mp hv
    exact (innerDeg_eq_two_iff_exists_outside_nbr G hC hind hvP).mp hdeg
  refine Finset.card_bij (fun v hv => s(v, (hchar v hv).choose)) ?_ ?_ ?_
  · intro v hv
    obtain ⟨hadj, hout⟩ := (hchar v hv).choose_spec
    have hvP : v ∈ P := (Finset.mem_filter.mp hv).1
    exact (mem_edgeBoundary_mk G P v _).mpr ⟨hadj, Or.inl ⟨hvP, hout⟩⟩
  · intro a₁ h₁ a₂ h₂ heq
    rcases Sym2.eq_iff.mp heq with ⟨h, _⟩ | ⟨h1, h2⟩
    · exact h
    · have ha₁P : a₁ ∈ P := (Finset.mem_filter.mp h₁).1
      have hout₂ : (hchar a₂ h₂).choose ∉ P := ((hchar a₂ h₂).choose_spec).2
      rw [h1] at ha₁P
      exact absurd ha₁P hout₂
  · intro e he
    simp only [edgeBoundary, Finset.mem_filter] at he
    obtain ⟨heE, u, huP, w', hw'P, heq⟩ := he
    subst heq
    have hadj : G.Adj u w' := by simpa using heE
    have hu2 : u ∈ P.filter (fun v => innerDeg G P v = 2) :=
      Finset.mem_filter.mpr
        ⟨huP, (innerDeg_eq_two_iff_exists_outside_nbr G hC hind huP).mpr ⟨w', hadj, hw'P⟩⟩
    refine ⟨u, hu2, ?_⟩
    show s(u, (hchar u hu2).choose) = s(u, w')
    have himg : s(u, (hchar u hu2).choose) ∈ edgeBoundary G P := by
      obtain ⟨hadj', hout'⟩ := (hchar u hu2).choose_spec
      exact (mem_edgeBoundary_mk G P u _).mpr ⟨hadj', Or.inl ⟨huP, hout'⟩⟩
    have hbase : s(u, w') ∈ edgeBoundary G P :=
      (mem_edgeBoundary_mk G P u w').mpr ⟨hadj, Or.inl ⟨huP, hw'P⟩⟩
    have heqq : s(u, (hchar u hu2).choose) = s(u, w') :=
      edgeBoundary_eq_of_mem_of_independent G hind himg hbase
        (Sym2.mem_mk_left u _) (Sym2.mem_mk_left u w')
    exact heqq

end SimpleGraph
