module

public import SnarkBounds.ColumnWordGraph
public import Cubic.Matching.External.Edmonds
public import Cubic.Basic

@[expose] public section


namespace SnarkBounds

/-- A graph is 3-edge-colourable if its edges can be partitioned into 3 perfect matchings. -/
def IsThreeEdgeColourable {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] : Prop :=
  ∃ N1 N2 N3 : Cubic.Matching.PerfectMatchingEdges G, N1.val ∪ N2.val ∪ N3.val = G.edgeFinset

/-- The vertex type of the Petersen-vertex expansion G(H, S, pi) of Definition def:petersen-expansion.
    Vertices in S are replaced by copies of the 9-vertex Petersen 3-pole,
    while vertices outside S are retained as base vertices. -/
inductive PetersenExpansionVertex {V : Type*} (S : Finset V)
  | pole (v : {x : V // x ∈ S}) (u : Fin 9)
  | base (w : {x : V // x ∉ S})
  deriving DecidableEq

instance instFintypePetersenExpansionVertex {V : Type*} [Fintype V] [DecidableEq V] (S : Finset V) :
    Fintype (PetersenExpansionVertex S) := by
  have hequiv : PetersenExpansionVertex S ≃ ({v : V // v ∈ S} × Fin 9) ⊕ {w : V // w ∉ S} := {
    toFun := fun x => match x with
      | .pole v u => Sum.inl (v, u)
      | .base w => Sum.inr w
    invFun := fun s => match s with
      | Sum.inl (v, u) => .pole v u
      | Sum.inr w => .base w
    left_inv := fun x => by cases x <;> rfl
    right_inv := fun s => by cases s with | inl p => rcases p with ⟨v, u⟩; rfl | inr w => rfl
  }
  exact Fintype.ofEquiv _ hequiv.symm

def incidentEdge {V : Type*} [Fintype V] [DecidableEq V] (H : SimpleGraph V) [DecidableRel H.Adj]
    (u v : V) (h : s(u, v) ∈ H.edgeFinset) : SimpleGraph.incident H u :=
  ⟨s(u, v), by simp [SimpleGraph.incident, h]⟩

def petersenExpansionRel {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (S : Finset V)
    (pi : (v : {x : V // x ∈ S}) → (SimpleGraph.incident H v.1) ≃ Fin 3)
    (x y : PetersenExpansionVertex S) : Prop :=
  match x, y with
  | .pole v1 u1, .pole v2 u2 =>
      if hv : v1 = v2 then
        petersenThreePole.Adj u1 u2
      else
        ∃ (he : s(v1.1, v2.1) ∈ H.edgeFinset),
          u1 = poleTerminal (pi v1 (incidentEdge H v1.1 v2.1 he)) ∧
          u2 = poleTerminal (pi v2 (incidentEdge H v2.1 v1.1 (by rwa [Sym2.eq_swap])))
  | .pole v1 u1, .base w2 =>
      ∃ (he : s(v1.1, w2.1) ∈ H.edgeFinset),
        u1 = poleTerminal (pi v1 (incidentEdge H v1.1 w2.1 he))
  | .base w1, .pole v2 u2 =>
      ∃ (he : s(w1.1, v2.1) ∈ H.edgeFinset),
        u2 = poleTerminal (pi v2 (incidentEdge H v2.1 w1.1 (by rwa [Sym2.eq_swap])))
  | .base w1, .base w2 =>
      H.Adj w1.1 w2.1

/-- Definition def:petersen-expansion (Petersen-vertex expansion):
    Constructs G(H, a, b) by replacing each vertex v in S (where |S| = a) with a copy of
    the Petersen 3-pole A, connecting its 3 dangling terminals according to the bijection pi,
    and leaving the b = |V(H) \ S| vertices unchanged. -/
def petersenExpansion {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (S : Finset V)
    (pi : (v : {x : V // x ∈ S}) → (SimpleGraph.incident H v.1) ≃ Fin 3) :
    SimpleGraph (PetersenExpansionVertex S) :=
  SimpleGraph.fromRel (petersenExpansionRel H S pi)

instance petersenExpansionDecidableAdj {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (S : Finset V)
    (pi : (v : {x : V // x ∈ S}) → (SimpleGraph.incident H v.1) ≃ Fin 3) :
    DecidableRel (petersenExpansion H S pi).Adj := by
  intro x y
  change Decidable (x ≠ y ∧ (petersenExpansionRel H S pi x y ∨ petersenExpansionRel H S pi y x))
  dsimp [petersenExpansionRel]
  cases x <;> cases y <;> infer_instance

private lemma edgeFinset_mem_iff_pair {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {e : Sym2 V} :
    e ∈ G.edgeFinset ↔ ∃ a b : V, G.Adj a b ∧ e = s(a, b) := by
  rw [SimpleGraph.mem_edgeFinset]
  induction e using Sym2.ind with
  | h a b =>
      constructor
      · intro h
        exact ⟨a, b, h, rfl⟩
      · rintro ⟨x, y, hxy, heq⟩
        rw [heq]
        exact hxy

lemma edgeFinset_mem_adj {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {a b : V} (h : s(a, b) ∈ G.edgeFinset) :
    G.Adj a b :=
  (SimpleGraph.mem_edgeSet G).mp (SimpleGraph.mem_edgeFinset.mp h)

lemma adj_mem_edgeFinset {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {a b : V} (h : G.Adj a b) :
    s(a, b) ∈ G.edgeFinset :=
  SimpleGraph.mem_edgeFinset.mpr ((SimpleGraph.mem_edgeSet G).mpr h)

private lemma pair_mem_boundary_iff {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (X : Finset V)
    (a b : V) (he : s(a, b) ∈ G.edgeFinset) :
    s(a, b) ∈ SimpleGraph.edgeBoundary G X ↔
      (a ∈ X ∧ b ∉ X) ∨ (b ∈ X ∧ a ∉ X) := by
  simp only [SimpleGraph.edgeBoundary, Finset.mem_filter, he, true_and]
  constructor
  · rintro ⟨u, hu, w, hw, huw⟩
    rcases Sym2.eq_iff.mp huw with h | h
    · rcases h with ⟨rfl, rfl⟩
      exact Or.inl ⟨hu, hw⟩
    · rcases h with ⟨rfl, rfl⟩
      exact Or.inr ⟨hu, hw⟩
  · rintro (h | h)
    · exact ⟨a, h.1, b, h.2, rfl⟩
    · exact ⟨b, h.1, a, h.2, Sym2.eq_swap⟩

private lemma not_diag_of_anchor {V : Type*} [Fintype V]
    (H : SimpleGraph V) [DecidableRel H.Adj] {a x : V} (h : s(a, x) ∈ H.edgeFinset) :
    x ≠ a := by
  intro hxa
  rw [← hxa] at h
  exact SimpleGraph.not_isDiag_of_mem_edgeFinset h (Sym2.mk_isDiag_iff.mpr rfl)

/-- The incident edge of `x` pointing at the anchor `a`, as an element of the
incident finset type at `x`. -/
def incidentRevPair {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] {a : V}
    (r : {x : V // s(a, x) ∈ H.edgeFinset}) : {e : Sym2 V // e ∈ SimpleGraph.incident H (r : V)} :=
  ⟨s(r, a), Finset.mem_filter.mpr ⟨by rw [Sym2.eq_swap]; exact r.2, Sym2.mem_mk_left _ _⟩⟩

/-- The incident edge of the anchor `a` pointing at the far vertex `r`, as an
element of the incident finset type at `a`. -/
def incidentOfPair {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] {a : V}
    (r : {x : V // s(a, x) ∈ H.edgeFinset}) : {e : Sym2 V // e ∈ SimpleGraph.incident H a} :=
  ⟨s(a, r), Finset.mem_filter.mpr ⟨r.2, Sym2.mem_mk_left _ _⟩⟩

/-- The finset of far endpoints of edges of `H` leaving the anchor `a`,
as a finset of anchored subtypes. -/
private def anchorAttach {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (a : V) :
    Finset {x : V // s(a, x) ∈ H.edgeFinset} :=
  (Finset.univ.filter (fun y : V => s(a, y) ∈ H.edgeFinset)).attach.image
    (fun p : {x : V // x ∈ Finset.univ.filter (fun y : V => s(a, y) ∈ H.edgeFinset)} =>
      (⟨(p : V), (Finset.mem_filter.mp p.2).2⟩ : {x : V // s(a, x) ∈ H.edgeFinset}))

private lemma mem_anchorAttach {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (a : V)
    (r : {x : V // s(a, x) ∈ H.edgeFinset}) : r ∈ anchorAttach H a := by
  refine Finset.mem_image.mpr ⟨⟨(r : V),
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, r.2⟩⟩, Finset.mem_attach _ _, ?_⟩
  rfl

private lemma card_anchorAttach {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (a : V) :
    (anchorAttach H a).card =
      (Finset.univ.filter (fun y : V => s(a, y) ∈ H.edgeFinset)).card := by
  rw [anchorAttach, Finset.card_image_of_injOn, Finset.card_attach]
  intro p1 h1 p2 h2 hEq
  have hval : (p1 : V) = (p2 : V) :=
    congrArg (fun z : {x : V // s(a, x) ∈ H.edgeFinset} => (z : V)) hEq
  exact Subtype.ext hval

private lemma anchor_card {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] {a : V} (hC : IsCubic H) :
    (anchorAttach H a).card = 3 := by
  have hbij : SimpleGraph.incident H a =
      (Finset.univ.filter (fun y : V => s(a, y) ∈ H.edgeFinset)).image
        (fun y : V => s(a, y)) := by
    ext e
    simp only [SimpleGraph.incident, Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨he, hmem⟩
      obtain ⟨y, hy⟩ := Sym2.mem_iff_exists.mp hmem
      exact ⟨y, by rw [← hy]; exact he, hy.symm⟩
    · rintro ⟨y, hy, rfl⟩
      exact ⟨hy, Sym2.mem_mk_left _ _⟩
  have h3 : (Finset.univ.filter (fun y : V => s(a, y) ∈ H.edgeFinset)).card =
      (SimpleGraph.incident H a).card := by
    rw [hbij, Finset.card_image_of_injOn]
    intro y1 hy1 y2 hy2 hEq
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hy1 hy2
    rcases Sym2.eq_iff.mp hEq with ⟨-, hy⟩ | ⟨hya, hyb⟩
    · exact hy
    · exact absurd hyb (not_diag_of_anchor H hy1)
  rw [card_anchorAttach, h3, hC a]

/-- The expansion vertex at the far end of the base edge `s(a, r)`: a pole
terminal selected by `pi` if the far endpoint lies in `S`, the retained base
vertex otherwise. -/
def attachAt {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (S : Finset V)
    (pi : (v : {x : V // x ∈ S}) → (SimpleGraph.incident H v.1) ≃ Fin 3)
    (a : V) (r : {x : V // s(a, x) ∈ H.edgeFinset}) : PetersenExpansionVertex S :=
  if h : (r : V) ∈ S then
    .pole ⟨(r : V), h⟩ (poleTerminal (pi ⟨(r : V), h⟩
      (incidentEdge H (r : V) a (by rw [Sym2.eq_swap]; exact r.2))))
  else
    .base ⟨(r : V), h⟩

lemma attachAt_of_mem {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (S : Finset V)
    (pi : (v : {x : V // x ∈ S}) → (SimpleGraph.incident H v.1) ≃ Fin 3)
    {a : V} {r : {x : V // s(a, x) ∈ H.edgeFinset}} (h : (r : V) ∈ S) :
    attachAt H S pi a r =
      .pole ⟨(r : V), h⟩ (poleTerminal (pi ⟨(r : V), h⟩ (incidentRevPair H r))) := dite_eq_left h

lemma attachAt_of_notMem {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (S : Finset V)
    (pi : (v : {x : V // x ∈ S}) → (SimpleGraph.incident H v.1) ≃ Fin 3)
    {a : V} {r : {x : V // s(a, x) ∈ H.edgeFinset}} (h : ¬((r : V) ∈ S)) :
    attachAt H S pi a r = .base ⟨(r : V), h⟩ := dite_eq_right h

private lemma attachAt_ne_pole {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (S : Finset V)
    (pi : (v : {x : V // x ∈ S}) → (SimpleGraph.incident H v.1) ≃ Fin 3)
    {a : V} (r : {x : V // s(a, x) ∈ H.edgeFinset})
    (vS : {x : V // x ∈ S}) (hv : a = vS.1) (u' : Fin 9) :
    attachAt H S pi a r ≠ PetersenExpansionVertex.pole vS u' := by
  intro h
  by_cases hr : (r : V) ∈ S
  · rw [attachAt_of_mem H S pi hr] at h
    have hval : ((⟨(r : V), hr⟩ : {x : V // x ∈ S}) : V) = (vS : V) :=
      congrArg Subtype.val (PetersenExpansionVertex.pole.inj h).1
    exact not_diag_of_anchor H r.2 (hval.trans hv.symm)
  · rw [attachAt_of_notMem H S pi hr] at h
    exact absurd h (by simp)

private lemma attachAt_ne_base {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (S : Finset V)
    (pi : (v : {x : V // x ∈ S}) → (SimpleGraph.incident H v.1) ≃ Fin 3)
    {a : V} (r : {x : V // s(a, x) ∈ H.edgeFinset})
    (wS : {x : V // x ∉ S}) (hv : a = wS.1) :
    attachAt H S pi a r ≠ PetersenExpansionVertex.base wS := by
  intro h
  by_cases hr : (r : V) ∈ S
  · rw [attachAt_of_mem H S pi hr] at h
    exact absurd h (by simp)
  · rw [attachAt_of_notMem H S pi hr] at h
    have hval : ((⟨(r : V), hr⟩ : {x : V // x ∉ S}) : V) = (wS : V) :=
      congrArg Subtype.val (PetersenExpansionVertex.base.inj h)
    exact not_diag_of_anchor H r.2 (hval.trans hv.symm)

private lemma attachAt_injective {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (S : Finset V)
    (pi : (v : {x : V // x ∈ S}) → (SimpleGraph.incident H v.1) ≃ Fin 3)
    {a : V} {r1 r2 : {x : V // s(a, x) ∈ H.edgeFinset}}
    (h : attachAt H S pi a r1 = attachAt H S pi a r2) : (r1 : V) = (r2 : V) := by
  by_cases h1 : (r1 : V) ∈ S
  · by_cases h2 : (r2 : V) ∈ S
    · rw [attachAt_of_mem H S pi h1, attachAt_of_mem H S pi h2] at h
      have hval : ((⟨(r1 : V), h1⟩ : {x : V // x ∈ S}) : V) =
          ((⟨(r2 : V), h2⟩ : {x : V // x ∈ S}) : V) :=
        congrArg Subtype.val (PetersenExpansionVertex.pole.inj h).1
      exact hval
    · rw [attachAt_of_mem H S pi h1, attachAt_of_notMem H S pi h2] at h
      exact absurd h (by simp)
  · by_cases h2 : (r2 : V) ∈ S
    · rw [attachAt_of_notMem H S pi h1, attachAt_of_mem H S pi h2] at h
      exact absurd h.symm (by simp)
    · rw [attachAt_of_notMem H S pi h1, attachAt_of_notMem H S pi h2] at h
      have hval : ((⟨(r1 : V), h1⟩ : {x : V // x ∉ S}) : V) =
          ((⟨(r2 : V), h2⟩ : {x : V // x ∉ S}) : V) :=
        congrArg Subtype.val (PetersenExpansionVertex.base.inj h)
      exact hval

/-- Adjacency of a retained base vertex with its attached far vertex. -/
private lemma adj_base_attachAt {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (S : Finset V)
    (pi : (v : {x : V // x ∈ S}) → (SimpleGraph.incident H v.1) ≃ Fin 3)
    (wS : {x : V // x ∉ S}) (r : {x : V // s(wS.1, x) ∈ H.edgeFinset}) :
    (petersenExpansion H S pi).Adj (.base wS) (attachAt H S pi wS.1 r) := by
  have hne : attachAt H S pi wS.1 r ≠ .base wS :=
    attachAt_ne_base H S pi r wS rfl
  show (SimpleGraph.fromRel (petersenExpansionRel H S pi)).Adj _ _
  rw [SimpleGraph.fromRel_adj]
  refine ⟨Ne.symm hne, Or.inl ?_⟩
  by_cases hr : (r : V) ∈ S
  · rw [attachAt_of_mem H S pi hr]
    dsimp only [petersenExpansionRel]
    exact ⟨r.2, rfl⟩
  · rw [attachAt_of_notMem H S pi hr]
    show H.Adj wS.1 (r : V)
    exact edgeFinset_mem_adj H r.2

/-- Adjacency of a pole vertex with the far vertex of an edge whose pole
terminal at `vS` is `u`. -/
private lemma adj_pole_attachAt {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (S : Finset V)
    (pi : (v : {x : V // x ∈ S}) → (SimpleGraph.incident H v.1) ≃ Fin 3)
    (vS : {x : V // x ∈ S}) (u : Fin 9) (r : {x : V // s(vS.1, x) ∈ H.edgeFinset})
    (hu : poleTerminal (pi vS (incidentOfPair H r)) = u) :
    (petersenExpansion H S pi).Adj (.pole vS u) (attachAt H S pi vS.1 r) := by
  have hne : attachAt H S pi vS.1 r ≠ .pole vS u :=
    attachAt_ne_pole H S pi r vS rfl u
  show (SimpleGraph.fromRel (petersenExpansionRel H S pi)).Adj _ _
  rw [SimpleGraph.fromRel_adj]
  refine ⟨Ne.symm hne, Or.inl ?_⟩
  by_cases hr : (r : V) ∈ S
  · rw [attachAt_of_mem H S pi hr]
    dsimp only [petersenExpansionRel]
    split
    · next hv => exact absurd (congrArg Subtype.val hv).symm (not_diag_of_anchor H r.2)
    · exact ⟨r.2, hu.symm, rfl⟩
  · rw [attachAt_of_notMem H S pi hr]
    dsimp only [petersenExpansionRel]
    exact ⟨r.2, hu.symm⟩

private lemma exists_attachAt_of_adj_base {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (S : Finset V)
    (pi : (v : {x : V // x ∈ S}) → (SimpleGraph.incident H v.1) ≃ Fin 3)
    (wS : {x : V // x ∉ S}) {y : PetersenExpansionVertex S}
    (hadj : (petersenExpansion H S pi).Adj (.base wS) y) :
    ∃ r : {x : V // s(wS.1, x) ∈ H.edgeFinset}, attachAt H S pi wS.1 r = y := by
  obtain ⟨-, hrel⟩ := (SimpleGraph.fromRel_adj (petersenExpansionRel H S pi) _ _).mp hadj
  cases y with
  | base x =>
      rcases hrel with h | h
      · dsimp only [petersenExpansionRel] at h
        have hnot : ¬(((⟨(x : V), adj_mem_edgeFinset H h⟩ :
            {x : V // s(wS.1, x) ∈ H.edgeFinset}) : V) ∈ S) := x.2
        exact ⟨⟨(x : V), adj_mem_edgeFinset H h⟩, by
          rw [attachAt_of_notMem H S pi hnot]⟩
      · dsimp only [petersenExpansionRel] at h
        have hnot : ¬(((⟨(x : V), adj_mem_edgeFinset H h.symm⟩ :
            {x : V // s(wS.1, x) ∈ H.edgeFinset}) : V) ∈ S) := x.2
        exact ⟨⟨(x : V), adj_mem_edgeFinset H h.symm⟩, by
          rw [attachAt_of_notMem H S pi hnot]⟩
  | pole v2 t =>
      rcases hrel with h | h
      · dsimp only [petersenExpansionRel] at h
        obtain ⟨he, ht⟩ := h
        have hmem : (((⟨(v2 : V), he⟩ :
            {x : V // s(wS.1, x) ∈ H.edgeFinset}) : V) ∈ S) := v2.2
        exact ⟨⟨(v2 : V), he⟩, by rw [attachAt_of_mem H S pi hmem, ht]; rfl⟩
      · dsimp only [petersenExpansionRel] at h
        obtain ⟨he, ht⟩ := h
        have hed : s(wS.1, (v2 : V)) ∈ H.edgeFinset := by
          rw [Sym2.eq_swap]
          exact he
        have hmem : (((⟨(v2 : V), hed⟩ :
            {x : V // s(wS.1, x) ∈ H.edgeFinset}) : V) ∈ S) := v2.2
        exact ⟨⟨(v2 : V), hed⟩, by rw [attachAt_of_mem H S pi hmem, ht]; rfl⟩

private lemma exists_attachAt_of_adj_pole {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (S : Finset V)
    (pi : (v : {x : V // x ∈ S}) → (SimpleGraph.incident H v.1) ≃ Fin 3)
    (vS : {x : V // x ∈ S}) (u : Fin 9) {y : PetersenExpansionVertex S}
    (hadj : (petersenExpansion H S pi).Adj (.pole vS u) y)
    (hy : ∀ t : Fin 9, y ≠ PetersenExpansionVertex.pole vS t) :
    ∃ r : {x : V // s(vS.1, x) ∈ H.edgeFinset},
      poleTerminal (pi vS (incidentOfPair H r)) = u ∧ attachAt H S pi vS.1 r = y := by
  obtain ⟨-, hrel⟩ := (SimpleGraph.fromRel_adj (petersenExpansionRel H S pi) _ _).mp hadj
  cases y with
  | base wS =>
      rcases hrel with h | h
      · dsimp only [petersenExpansionRel] at h
        obtain ⟨he, hu⟩ := h
        have hnot : ¬(((⟨(wS : V), he⟩ :
            {x : V // s(vS.1, x) ∈ H.edgeFinset}) : V) ∈ S) := wS.2
        exact ⟨⟨(wS : V), he⟩, hu.symm, by rw [attachAt_of_notMem H S pi hnot]⟩
      · dsimp only [petersenExpansionRel] at h
        obtain ⟨he, hu⟩ := h
        have hed : s(vS.1, (wS : V)) ∈ H.edgeFinset := by
          rw [Sym2.eq_swap]
          exact he
        have hnot : ¬(((⟨(wS : V), hed⟩ :
            {x : V // s(vS.1, x) ∈ H.edgeFinset}) : V) ∈ S) := wS.2
        exact ⟨⟨(wS : V), hed⟩, hu.symm, by rw [attachAt_of_notMem H S pi hnot]⟩
  | pole v2 t =>
      rcases hrel with h | h
      · dsimp only [petersenExpansionRel] at h
        split at h
        · next hv => exact (hy t (by rw [hv])).elim
        · obtain ⟨he, hu1, hu2⟩ := h
          have hmem : (((⟨(v2 : V), he⟩ :
              {x : V // s(vS.1, x) ∈ H.edgeFinset}) : V) ∈ S) := v2.2
          exact ⟨⟨(v2 : V), he⟩, hu1.symm, by rw [attachAt_of_mem H S pi hmem, hu2]; rfl⟩
      · dsimp only [petersenExpansionRel] at h
        split at h
        · next hv => exact (hy t (by rw [hv])).elim
        · obtain ⟨he, hu2, hu1⟩ := h
          have hed : s(vS.1, (v2 : V)) ∈ H.edgeFinset := by
            rw [Sym2.eq_swap]
            exact he
          have hmem : (((⟨(v2 : V), hed⟩ :
              {x : V // s(vS.1, x) ∈ H.edgeFinset}) : V) ∈ S) := v2.2
          exact ⟨⟨(v2 : V), hed⟩, hu1.symm, by rw [attachAt_of_mem H S pi hmem, hu2]; rfl⟩

lemma petersenExpansion_order {V : Type*} [Fintype V] [DecidableEq V] (S : Finset V) :
    Fintype.card (PetersenExpansionVertex S) = 9 * S.card + (Finset.univ \ S).card := by
  classical
  have hequiv : PetersenExpansionVertex S ≃ ({v : V // v ∈ S} × Fin 9) ⊕ {w : V // w ∉ S} := {
    toFun := fun x => match x with
      | .pole v u => Sum.inl (v, u)
      | .base w => Sum.inr w
    invFun := fun s => match s with
      | Sum.inl (v, u) => .pole v u
      | Sum.inr w => .base w
    left_inv := fun x => by cases x <;> rfl
    right_inv := fun s => by cases s with | inl p => rcases p with ⟨v, u⟩; rfl | inr w => rfl
  }
  rw [Fintype.card_congr hequiv, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]
  have hS : Fintype.card {v : V // v ∈ S} = S.card := Fintype.card_coe S
  have hCompl : Fintype.card {w : V // w ∉ S} = (Finset.univ \ S).card := by
    rw [Fintype.card_subtype (fun w => w ∉ S)]
    have h2 : Finset.univ.filter (fun w => w ∉ S) = Finset.univ \ S := by
      ext x; simp
    rw [h2]
  rw [hS, hCompl]
  ring

theorem petersenExpansion_cubic {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (hC : IsCubic H) (S : Finset V)
    (pi : (v : {x : V // x ∈ S}) → (SimpleGraph.incident H v.1) ≃ Fin 3) :
    IsCubic (petersenExpansion H S pi) := by
  classical
  intro x
  cases x with
  | base wS =>
      have himg : SimpleGraph.incident (petersenExpansion H S pi) (.base wS) =
          (anchorAttach H wS.1).image
            (fun r : {x : V // s(wS.1, x) ∈ H.edgeFinset} =>
              s(.base wS, attachAt H S pi wS.1 r)) := by
        ext e
        simp only [SimpleGraph.incident, Finset.mem_filter, Finset.mem_image]
        constructor
        · rintro ⟨he, hmem⟩
          obtain ⟨a, b, hadj, rfl⟩ := (edgeFinset_mem_iff_pair _).mp he
          rcases Sym2.mem_iff.mp hmem with rfl | rfl
          · obtain ⟨r, hr⟩ := exists_attachAt_of_adj_base H S pi wS hadj
            exact ⟨r, mem_anchorAttach H _ r, by rw [hr]⟩
          · obtain ⟨r, hr⟩ := exists_attachAt_of_adj_base H S pi wS hadj.symm
            exact ⟨r, mem_anchorAttach H _ r, by rw [hr, Sym2.eq_swap]⟩
        · rintro ⟨r, _, rfl⟩
          exact ⟨adj_mem_edgeFinset _ (adj_base_attachAt H S pi wS r), Sym2.mem_mk_left _ _⟩
      have hinj : Set.InjOn
          (fun r : {x : V // s(wS.1, x) ∈ H.edgeFinset} =>
            s(.base wS, attachAt H S pi wS.1 r))
          (anchorAttach H wS.1) := by
        intro r1 hr1 r2 hr2 hEq
        rw [Finset.mem_coe] at hr1 hr2
        rcases Sym2.eq_iff.mp hEq with ⟨-, hf⟩ | ⟨hf, -⟩
        · exact Subtype.ext (attachAt_injective H S pi hf)
        · exact absurd hf.symm (attachAt_ne_base H S pi r2 wS rfl)
      rw [himg, Finset.card_image_of_injOn hinj, anchor_card H hC]
  | pole vS u =>
      have himg : SimpleGraph.incident (petersenExpansion H S pi) (.pole vS u) =
          ((SimpleGraph.incident petersenThreePole u).image
            (fun e0 => Sym2.map (PetersenExpansionVertex.pole vS) e0)) ∪
          (((anchorAttach H vS.1).filter
            (fun r : {x : V // s(vS.1, x) ∈ H.edgeFinset} =>
              poleTerminal (pi vS (incidentOfPair H r)) = u)).image
            (fun r : {x : V // s(vS.1, x) ∈ H.edgeFinset} =>
              s(.pole vS u, attachAt H S pi vS.1 r))) := by
        ext e
        simp only [SimpleGraph.incident, Finset.mem_filter, Finset.mem_union, Finset.mem_image]
        have key : ∀ y : PetersenExpansionVertex S,
            (petersenExpansion H S pi).Adj (.pole vS u) y →
            ((∃ e0 : Sym2 (Fin 9),
                (e0 ∈ petersenThreePole.edgeFinset ∧ u ∈ e0) ∧
                Sym2.map (PetersenExpansionVertex.pole vS) e0 = s(.pole vS u, y)) ∨
             (∃ r : {x : V // s(vS.1, x) ∈ H.edgeFinset},
                (r ∈ anchorAttach H vS.1 ∧
                  poleTerminal (pi vS (incidentOfPair H r)) = u) ∧
                s(.pole vS u, attachAt H S pi vS.1 r) = s(.pole vS u, y))) := by
          intro y hadj
          cases y with
          | pole v2 t =>
              by_cases hv2 : v2 = vS
              · subst hv2
                have hu2t : petersenThreePole.Adj u t := by
                  rcases (SimpleGraph.fromRel_adj (petersenExpansionRel H S pi) _ _).mp hadj
                    with ⟨-, h | h⟩
                  · dsimp only [petersenExpansionRel] at h
                    split at h
                    · exact h
                    · next hv => exact absurd rfl hv
                  · dsimp only [petersenExpansionRel] at h
                    split at h
                    · exact h.symm
                    · next hv => exact absurd rfl hv
                exact Or.inl ⟨s(u, t),
                  ⟨adj_mem_edgeFinset petersenThreePole hu2t,
                    Sym2.mem_mk_left _ _⟩, by rw [Sym2.map_mk]⟩
              · obtain ⟨r, hru, hr⟩ := exists_attachAt_of_adj_pole H S pi vS u hadj
                  (fun t' hEq => hv2 (PetersenExpansionVertex.pole.inj hEq).1)
                exact Or.inr ⟨r, ⟨mem_anchorAttach H _ r, hru⟩, by rw [hr]⟩
          | base wS =>
              obtain ⟨r, hru, hr⟩ := exists_attachAt_of_adj_pole H S pi vS u hadj
                (fun t' hEq => absurd hEq (by simp))
              exact Or.inr ⟨r, ⟨mem_anchorAttach H _ r, hru⟩, by rw [hr]⟩
        constructor
        · rintro ⟨he, hmem⟩
          obtain ⟨a, b, hadj, rfl⟩ := (edgeFinset_mem_iff_pair _).mp he
          rcases Sym2.mem_iff.mp hmem with rfl | rfl
          · exact key b hadj
          · rw [Sym2.eq_swap]
            exact key a hadj.symm
        · rintro (hInt | hExt)
          · obtain ⟨e0, he0, rfl⟩ := hInt
            obtain ⟨u2, hu2e, hu2adj⟩ :
                ∃ u2 : Fin 9, e0 = s(u, u2) ∧ petersenThreePole.Adj u u2 := by
              obtain ⟨u1, w1, hadj0, rfl⟩ :=
                (edgeFinset_mem_iff_pair petersenThreePole).mp he0.1
              rcases Sym2.mem_iff.mp he0.2 with rfl | rfl
              · exact ⟨w1, rfl, hadj0⟩
              · exact ⟨u1, Sym2.eq_swap, hadj0.symm⟩
            rw [hu2e, Sym2.map_mk]
            have hexp : (petersenExpansion H S pi).Adj (.pole vS u) (.pole vS u2) := by
              show (SimpleGraph.fromRel _).Adj _ _
              rw [SimpleGraph.fromRel_adj]
              refine ⟨fun hne => hu2adj.ne (PetersenExpansionVertex.pole.inj hne).2, ?_⟩
              dsimp only [petersenExpansionRel]
              rw [dite_eq_left rfl]
              exact Or.inl hu2adj
            exact ⟨adj_mem_edgeFinset _ hexp, Sym2.mem_mk_left _ _⟩
          · obtain ⟨r, hr, rfl⟩ := hExt
            exact ⟨adj_mem_edgeFinset _ (adj_pole_attachAt H S pi vS u r hr.2),
              Sym2.mem_mk_left _ _⟩
      rw [himg]
      have hI := Finset.card_union_add_card_inter
        ((SimpleGraph.incident petersenThreePole u).image
          (fun e0 => Sym2.map (PetersenExpansionVertex.pole vS) e0))
        (((anchorAttach H vS.1).filter
          (fun r : {x : V // s(vS.1, x) ∈ H.edgeFinset} =>
            poleTerminal (pi vS (incidentOfPair H r)) = u)).image
          (fun r : {x : V // s(vS.1, x) ∈ H.edgeFinset} =>
            s(.pole vS u, attachAt H S pi vS.1 r)))
      have hdisj : (((SimpleGraph.incident petersenThreePole u).image
            (fun e0 => Sym2.map (PetersenExpansionVertex.pole vS) e0)) ∩
          (((anchorAttach H vS.1).filter
            (fun r : {x : V // s(vS.1, x) ∈ H.edgeFinset} =>
              poleTerminal (pi vS (incidentOfPair H r)) = u)).image
            (fun r : {x : V // s(vS.1, x) ∈ H.edgeFinset} =>
              s(.pole vS u, attachAt H S pi vS.1 r)))) = ∅ := by
        apply Finset.eq_empty_of_forall_notMem
        intro e he
        have h1 := (Finset.mem_inter.mp he).1
        have h2 := (Finset.mem_inter.mp he).2
        obtain ⟨e0, he0, hmap⟩ := Finset.mem_image.mp h1
        obtain ⟨u2, hu2e, hu2adj⟩ :
            ∃ u2 : Fin 9, e0 = s(u, u2) ∧ petersenThreePole.Adj u u2 := by
          obtain ⟨u1, w1, hadj0, rfl⟩ :=
            (edgeFinset_mem_iff_pair petersenThreePole).mp (Finset.mem_filter.mp he0).1
          rcases Sym2.mem_iff.mp (Finset.mem_filter.mp he0).2 with rfl | rfl
          · exact ⟨w1, rfl, hadj0⟩
          · exact ⟨u1, Sym2.eq_swap, hadj0.symm⟩
        obtain ⟨r, hr, hedge⟩ := Finset.mem_image.mp h2
        have hEq := hmap.trans hedge.symm
        rw [hu2e, Sym2.map_mk] at hEq
        rcases Sym2.eq_iff.mp hEq with ⟨-, hf⟩ | ⟨hf, -⟩
        · exact attachAt_ne_pole H S pi r vS rfl u2 hf.symm
        · exact attachAt_ne_pole H S pi r vS rfl u hf.symm
      rw [hdisj, Finset.card_empty] at hI
      simp only [Nat.add_zero] at hI
      have hpoleinj : Function.Injective (PetersenExpansionVertex.pole vS) :=
        fun p q h => (PetersenExpansionVertex.pole.inj h).2
      have hIntCard : ((SimpleGraph.incident petersenThreePole u).image
          (fun e0 => Sym2.map (PetersenExpansionVertex.pole vS) e0)).card =
          (SimpleGraph.incident petersenThreePole u).card :=
        Finset.card_image_of_injOn (by
          intro e1 _h1 e2 _h2 hEq
          exact Sym2.map.injective hpoleinj hEq)
      rw [petersenThreePole_incident_degree] at hIntCard
      have hExtCard : (((anchorAttach H vS.1).filter
          (fun r : {x : V // s(vS.1, x) ∈ H.edgeFinset} =>
            poleTerminal (pi vS (incidentOfPair H r)) = u)).image
          (fun r : {x : V // s(vS.1, x) ∈ H.edgeFinset} =>
            s(.pole vS u, attachAt H S pi vS.1 r))).card =
          ((anchorAttach H vS.1).filter
          (fun r : {x : V // s(vS.1, x) ∈ H.edgeFinset} =>
            poleTerminal (pi vS (incidentOfPair H r)) = u)).card :=
        Finset.card_image_of_injOn (by
          intro r1 hr1 r2 hr2 hEq
          rw [Finset.mem_coe] at hr1 hr2
          rw [Finset.mem_filter] at hr1 hr2
          rcases Sym2.eq_iff.mp hEq with ⟨-, hf⟩ | ⟨hf, -⟩
          · exact Subtype.ext (attachAt_injective H S pi hf)
          · exact (attachAt_ne_pole H S pi r2 vS rfl u hf.symm).elim)
      have hfiltCard : (((anchorAttach H vS.1).filter
          (fun r : {x : V // s(vS.1, x) ∈ H.edgeFinset} =>
            poleTerminal (pi vS (incidentOfPair H r)) = u)).card =
          if u = 0 ∨ u = 3 ∨ u = 4 then 1 else 0) := by
        have hle : ((anchorAttach H vS.1).filter
            (fun r : {x : V // s(vS.1, x) ∈ H.edgeFinset} =>
              poleTerminal (pi vS (incidentOfPair H r)) = u)).card ≤ 1 := by
          refine Finset.card_le_one.mpr ?_
          rintro r1 hr1 r2 hr2
          rw [Finset.mem_filter] at hr1 hr2
          have hpi : pi vS (incidentOfPair H r1) = pi vS (incidentOfPair H r2) :=
            poleTerminal_injective (by rw [hr1.2, hr2.2])
          have hval : s(vS.1, (r1 : V)) = s(vS.1, (r2 : V)) :=
            congrArg Subtype.val ((pi vS).injective hpi)
          rcases Sym2.eq_iff.mp hval with ⟨-, hv⟩ | ⟨hya, hyb⟩
          · exact Subtype.ext hv
          · exact absurd hyb (not_diag_of_anchor H r1.2)
        by_cases hterm : u = 0 ∨ u = 3 ∨ u = 4
        · obtain ⟨j, hj⟩ : ∃ j : Fin 3, poleTerminal j = u := by
            rcases hterm with rfl | rfl | rfl
            · exact ⟨0, rfl⟩
            · exact ⟨1, rfl⟩
            · exact ⟨2, rfl⟩
          obtain ⟨y, hy⟩ :=
            Sym2.mem_iff_exists.mp (Finset.mem_filter.mp ((pi vS).symm j).2).2
          have hry : s(vS.1, y) ∈ H.edgeFinset := by
            rw [← hy]
            exact (Finset.mem_filter.mp ((pi vS).symm j).2).1
          have hpp : incidentOfPair H (⟨y, hry⟩ : {x : V // s(vS.1, x) ∈ H.edgeFinset}) =
              (pi vS).symm j := by
            refine Subtype.ext ?_
            exact hy.symm
          have hmem0 : (⟨y, hry⟩ : {x : V // s(vS.1, x) ∈ H.edgeFinset}) ∈
              (anchorAttach H vS.1).filter
                (fun r : {x : V // s(vS.1, x) ∈ H.edgeFinset} =>
                  poleTerminal (pi vS (incidentOfPair H r)) = u) := by
            refine Finset.mem_filter.mpr ⟨mem_anchorAttach H _ _, ?_⟩
            rw [hpp, Equiv.apply_symm_apply, hj]
          have hpos : 0 < ((anchorAttach H vS.1).filter
              (fun r : {x : V // s(vS.1, x) ∈ H.edgeFinset} =>
                poleTerminal (pi vS (incidentOfPair H r)) = u)).card :=
            Finset.card_pos.mpr ⟨_, hmem0⟩
          rw [ite_eq_left hterm]
          omega
        · have hempty : ((anchorAttach H vS.1).filter
              (fun r : {x : V // s(vS.1, x) ∈ H.edgeFinset} =>
                poleTerminal (pi vS (incidentOfPair H r)) = u)) = ∅ := by
            apply Finset.eq_empty_of_forall_notMem
            rintro r hr
            have hcon := (Finset.mem_filter.mp hr).2
            rcases poleTerminal_trichotomy (pi vS (incidentOfPair H r)) with h | h | h
            · exact hterm (Or.inl (by rw [← hcon, h]))
            · exact hterm (Or.inr (Or.inl (by rw [← hcon, h])))
            · exact hterm (Or.inr (Or.inr (by rw [← hcon, h])))
          rw [ite_eq_right hterm, hempty]
          rfl
      rw [hExtCard, hfiltCard] at hI
      by_cases hterm : u = 0 ∨ u = 3 ∨ u = 4
      · rw [ite_eq_left hterm] at hIntCard hI
        omega
      · rw [ite_eq_right hterm] at hIntCard hI
        omega

lemma petersenExpansion_size {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (hC : IsCubic H) (S : Finset V)
    (pi : (v : {x : V // x ∈ S}) → (SimpleGraph.incident H v.1) ≃ Fin 3) :
    2 * (petersenExpansion H S pi).edgeFinset.card = 27 * S.card + 3 * (Finset.univ \ S).card := by
  have h := cubic_edge_count (petersenExpansion H S pi) (petersenExpansion_cubic H hC S pi)
  rw [petersenExpansion_order] at h
  omega

def expansionOrigin {V : Type*} {S : Finset V} :
    PetersenExpansionVertex S -> V
  | .pole v _ => v.1
  | .base w => w.1

noncomputable def expansionEdge {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (S : Finset V)
    (pi : (v : {x : V // x ∈ S}) -> (SimpleGraph.incident H v.1) ≃ Fin 3)
    (e : {q : Sym2 V // q ∈ H.edgeFinset}) : Sym2 (PetersenExpansionVertex S) :=
  let a := Classical.choose (sym2_exists e.1)
  let hb := Classical.choose_spec (sym2_exists e.1)
  let b := Classical.choose hb
  let hab := Classical.choose_spec hb
  have he : s(a, b) ∈ H.edgeFinset := by
    rw [← hab]
    exact e.2
  s(attachAt H S pi b ⟨a, by rwa [Sym2.eq_swap]⟩,
    attachAt H S pi a ⟨b, he⟩)

lemma expansionEdge_origin {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (S : Finset V)
    (pi : (v : {x : V // x ∈ S}) -> (SimpleGraph.incident H v.1) ≃ Fin 3)
    (e : {q : Sym2 V // q ∈ H.edgeFinset}) :
    Sym2.map (expansionOrigin (S := S)) (expansionEdge H S pi e) = e.1 := by
  classical
  simp only [expansionEdge, Sym2.map_mk]
  have horigin (x y : V) (he : s(x, y) ∈ H.edgeFinset) :
      expansionOrigin (attachAt H S pi x ⟨y, he⟩) = y := by
    by_cases hy : y ∈ S
    · rw [attachAt_of_mem H S pi hy]
      rfl
    · rw [attachAt_of_notMem H S pi hy]
      rfl
  rw [horigin, horigin]
  simpa only [Sym2.eq_swap] using
    (Classical.choose_spec (Classical.choose_spec (sym2_exists e.1))).symm

lemma expansionEdge_injective {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (S : Finset V)
    (pi : (v : {x : V // x ∈ S}) -> (SimpleGraph.incident H v.1) ≃ Fin 3) :
    Function.Injective (expansionEdge H S pi) := by
  intro e f hef
  apply Subtype.ext
  rw [← expansionEdge_origin H S pi e, ← expansionEdge_origin H S pi f, hef]

lemma expansionEdge_mem {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (S : Finset V)
    (pi : (v : {x : V // x ∈ S}) -> (SimpleGraph.incident H v.1) ≃ Fin 3)
    (e : {q : Sym2 V // q ∈ H.edgeFinset}) :
    expansionEdge H S pi e ∈ (petersenExpansion H S pi).edgeFinset := by
  classical
  simp only [expansionEdge]
  let a := Classical.choose (sym2_exists e.1)
  let hb := Classical.choose_spec (sym2_exists e.1)
  let b := Classical.choose hb
  have hab := Classical.choose_spec hb
  change s(attachAt H S pi b ⟨a, _⟩, attachAt H S pi a ⟨b, _⟩) ∈ _
  have he : s(a, b) ∈ H.edgeFinset := by
    rw [← hab]
    exact e.2
  by_cases ha : a ∈ S
  · let aS : {x : V // x ∈ S} := ⟨a, ha⟩
    let r : {x : V // s(a, x) ∈ H.edgeFinset} := ⟨b, he⟩
    have hadj := adj_pole_attachAt H S pi aS
      (poleTerminal (pi aS (incidentOfPair H r))) r rfl
    have hsource : attachAt H S pi b
        ⟨a, by rwa [Sym2.eq_swap]⟩ =
        PetersenExpansionVertex.pole aS
          (poleTerminal (pi aS (incidentOfPair H r))) := by
      rw [attachAt_of_mem H S pi ha]
      congr 2
    rw [hsource]
    exact adj_mem_edgeFinset _ hadj

  · let aS : {x : V // x ∉ S} := ⟨a, ha⟩
    let r : {x : V // s(a, x) ∈ H.edgeFinset} := ⟨b, he⟩
    have hadj := adj_base_attachAt H S pi aS r
    have hsource : attachAt H S pi b
        ⟨a, by rwa [Sym2.eq_swap]⟩ = PetersenExpansionVertex.base aS := by
      rw [attachAt_of_notMem H S pi ha]
    rw [hsource]
    exact adj_mem_edgeFinset _ hadj

/-- The vertices of one expanded pole which lie on a specified global
shore. -/
def poleSection {V : Type*} [DecidableEq V]
    {S : Finset V} (X : Finset (PetersenExpansionVertex S))
    (vS : {x : V // x ∈ S}) : Finset (Fin 9) :=
  Finset.univ.filter (fun u => PetersenExpansionVertex.pole vS u ∈ X)

/-- Persistent realization of an internal edge of one Petersen pole in the
expanded graph. -/
def poleEdgeEmbedding {V : Type*} {S : Finset V}
    (vS : {x : V // x ∈ S}) (e : Sym2 (Fin 9)) :
    Sym2 (PetersenExpansionVertex S) :=
  Sym2.map (PetersenExpansionVertex.pole vS) e

lemma poleEdgeEmbedding_injective {V : Type*} {S : Finset V}
    (vS : {x : V // x ∈ S}) : Function.Injective (poleEdgeEmbedding vS) := by
  intro e f hef
  induction e using Sym2.ind with
  | h a b =>
      induction f using Sym2.ind with
      | h c d =>
          simp only [poleEdgeEmbedding, Sym2.map_mk] at hef
          rcases Sym2.eq_iff.mp hef with h | h
          · apply Sym2.eq_iff.mpr
            left
            exact ⟨(PetersenExpansionVertex.pole.inj h.1).2,
              (PetersenExpansionVertex.pole.inj h.2).2⟩
          · apply Sym2.eq_iff.mpr
            right
            exact ⟨(PetersenExpansionVertex.pole.inj h.1).2,
              (PetersenExpansionVertex.pole.inj h.2).2⟩

lemma poleEdgeEmbedding_mem {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (S : Finset V)
    (pi : (v : {x : V // x ∈ S}) → (SimpleGraph.incident H v.1) ≃ Fin 3)
    (vS : {x : V // x ∈ S}) (e : Sym2 (Fin 9))
    (he : e ∈ petersenThreePole.edgeFinset) :
    poleEdgeEmbedding vS e ∈ (petersenExpansion H S pi).edgeFinset := by
  induction e using Sym2.ind with
  | h u w =>
      have hadj : petersenThreePole.Adj u w := edgeFinset_mem_adj _ he
      apply adj_mem_edgeFinset
      show (SimpleGraph.fromRel (petersenExpansionRel H S pi)).Adj
        (.pole vS u) (.pole vS w)
      rw [SimpleGraph.fromRel_adj]
      refine ⟨?_, Or.inl ?_⟩
      · intro huw
        exact hadj.ne ((PetersenExpansionVertex.pole.inj huw).2)
      · dsimp only [petersenExpansionRel]
        rw [dite_eq_left rfl]
        exact hadj

/-- The internal crossing links of one expanded pole, with their global edge
identities. -/
private def embeddedPoleBoundary {V : Type*} [DecidableEq V]
    {S : Finset V} (X : Finset (PetersenExpansionVertex S))
    (vS : {x : V // x ∈ S}) : Finset (Sym2 (PetersenExpansionVertex S)) :=
  (SimpleGraph.edgeBoundary petersenThreePole (poleSection X vS)).image (poleEdgeEmbedding vS)

private lemma embeddedPoleBoundary_card {V : Type*} [DecidableEq V]
    {S : Finset V} (X : Finset (PetersenExpansionVertex S))
    (vS : {x : V // x ∈ S}) :
    (embeddedPoleBoundary X vS).card =
      (SimpleGraph.edgeBoundary petersenThreePole (poleSection X vS)).card := by
  exact Finset.card_image_of_injective _ (poleEdgeEmbedding_injective vS)

private lemma embeddedPoleBoundary_subset {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (S : Finset V)
    (pi : (v : {x : V // x ∈ S}) → (SimpleGraph.incident H v.1) ≃ Fin 3)
    (X : Finset (PetersenExpansionVertex S)) (vS : {x : V // x ∈ S}) :
    embeddedPoleBoundary X vS ⊆ SimpleGraph.edgeBoundary (petersenExpansion H S pi) X := by
  intro edge hedge
  obtain ⟨localEdge, hlocalBoundary, rfl⟩ := Finset.mem_image.mp hedge
  simp only [SimpleGraph.edgeBoundary, Finset.mem_filter] at hlocalBoundary
  obtain ⟨hlocalEdge, u, hu, w, hw, huw⟩ := hlocalBoundary
  apply Finset.mem_filter.mpr
  refine ⟨poleEdgeEmbedding_mem H S pi vS localEdge hlocalEdge, ?_⟩
  refine ⟨.pole vS u, ?_, .pole vS w, ?_, ?_⟩
  · exact (Finset.mem_filter.mp hu).2
  · intro hwX
    exact hw (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hwX⟩)
  · rw [huw, poleEdgeEmbedding, Sym2.map_mk]

/-- The base shore obtained by assigning every expanded vertex to the side
containing at least two of its three terminals. -/
def expansionProjectedShore {V : Type*} [Fintype V] [DecidableEq V]
    (S : Finset V)
    (X : Finset (PetersenExpansionVertex S)) : Finset V :=
  Finset.univ.filter fun v =>
    if hv : v ∈ S then
      2 ≤ ((poleSection X ⟨v, hv⟩) ∩ petersenPoleTerminals).card
    else
      PetersenExpansionVertex.base ⟨v, hv⟩ ∈ X

private lemma mem_expansionProjectedShore_of_mem
    {V : Type*} [Fintype V] [DecidableEq V]
    (S : Finset V)
    (X : Finset (PetersenExpansionVertex S)) (v : V) (hv : v ∈ S) :
    v ∈ expansionProjectedShore S X ↔
      2 ≤ ((poleSection X ⟨v, hv⟩) ∩ petersenPoleTerminals).card := by
  simp [expansionProjectedShore, hv]

private lemma mem_expansionProjectedShore_of_notMem
    {V : Type*} [Fintype V] [DecidableEq V]
    (S : Finset V)
    (X : Finset (PetersenExpansionVertex S)) (v : V) (hv : v ∉ S) :
    v ∈ expansionProjectedShore S X ↔
      PetersenExpansionVertex.base ⟨v, hv⟩ ∈ X := by
  simp [expansionProjectedShore, hv]

private lemma poleSection_card_lt_nine_of_not_mem_projected
    {V : Type*} [Fintype V] [DecidableEq V]
    (S : Finset V)
    (X : Finset (PetersenExpansionVertex S))
    (vS : {x : V // x ∈ S})
    (hv : vS.1 ∉ expansionProjectedShore S X) :
    (poleSection X vS).card < 9 := by
  have hnotMajority : ¬2 ≤
      ((poleSection X vS) ∩ petersenPoleTerminals).card := by
    intro h
    exact hv ((mem_expansionProjectedShore_of_mem
      S X vS.1 vS.2).mpr h)
  have hle : (poleSection X vS).card ≤ 9 := by
    have := Finset.card_le_card (Finset.subset_univ (poleSection X vS))
    simpa using this
  by_contra hnot
  have hcard : (poleSection X vS).card = 9 := by omega
  have hfull : poleSection X vS = Finset.univ := by
    apply Finset.eq_of_subset_of_card_le (Finset.subset_univ _)
    simp [hcard]
  have htermCard :
      ((poleSection X vS) ∩ petersenPoleTerminals).card = 3 := by
    rw [hfull, Finset.univ_inter]
    decide +kernel
  omega

private lemma expansionProjectedShore_compl
    {V : Type*} [Fintype V] [DecidableEq V]
    (S : Finset V)
    (X : Finset (PetersenExpansionVertex S)) :
    expansionProjectedShore S (Finset.univ \ X) =
      Finset.univ \ expansionProjectedShore S X := by
  ext v
  by_cases hv : v ∈ S
  · let vS : {x : V // x ∈ S} := ⟨v, hv⟩
    have hsection : poleSection (Finset.univ \ X) vS =
        Finset.univ \ poleSection X vS := by
      ext u
      simp [poleSection]
    rw [mem_expansionProjectedShore_of_mem S (Finset.univ \ X) v hv]
    simp only [Finset.mem_sdiff, Finset.mem_univ, true_and]
    rw [mem_expansionProjectedShore_of_mem S X v hv, hsection]
    exact petersenPoleTerminals_majority_complement (poleSection X vS)
  · rw [mem_expansionProjectedShore_of_notMem S (Finset.univ \ X) v hv]
    simp only [Finset.mem_sdiff, Finset.mem_univ, true_and]
    rw [mem_expansionProjectedShore_of_notMem S X v hv]

private lemma explicitExpansionEdge_mem
    {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (S : Finset V)
    (pi : (v : {x : V // x ∈ S}) → (SimpleGraph.incident H v.1) ≃ Fin 3)
    (a b : V) (he : s(a, b) ∈ H.edgeFinset) :
    s(attachAt H S pi b
        (⟨a, by rwa [Sym2.eq_swap]⟩ :
          {x : V // s(b, x) ∈ H.edgeFinset}),
      attachAt H S pi a
        (⟨b, he⟩ : {x : V // s(a, x) ∈ H.edgeFinset})) ∈
      (petersenExpansion H S pi).edgeFinset := by
  by_cases ha : a ∈ S
  · let aS : {x : V // x ∈ S} := ⟨a, ha⟩
    let r : {x : V // s(a, x) ∈ H.edgeFinset} := ⟨b, he⟩
    have hadj := adj_pole_attachAt H S pi aS
      (poleTerminal (pi aS (incidentOfPair H r))) r rfl
    rw [attachAt_of_mem H S pi ha]
    exact adj_mem_edgeFinset _ hadj
  · let aS : {x : V // x ∉ S} := ⟨a, ha⟩
    let r : {x : V // s(a, x) ∈ H.edgeFinset} := ⟨b, he⟩
    have hadj := adj_base_attachAt H S pi aS r
    rw [attachAt_of_notMem H S pi ha]
    exact adj_mem_edgeFinset _ hadj

/-- Incident base edges whose terminal at an expanded vertex disagrees with
the majority-terminal side chosen by `expansionProjectedShore`. -/
private def poleDisagreementEdges {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (S : Finset V)
    (pi : (v : {x : V // x ∈ S}) → (SimpleGraph.incident H v.1) ≃ Fin 3)
    (X : Finset (PetersenExpansionVertex S)) (vS : {x : V // x ∈ S}) :
    Finset (SimpleGraph.incident H vS.1) :=
  (Finset.univ : Finset (SimpleGraph.incident H vS.1)).filter fun e =>
    decide ((PetersenExpansionVertex.pole vS (poleTerminal (pi vS e)) ∈ X) ↔
      ¬ 2 ≤ ((poleSection X vS) ∩ petersenPoleTerminals).card)

private lemma incidentOfPair_mem_poleDisagreementEdges_iff
    {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (S : Finset V)
    (pi : (v : {x : V // x ∈ S}) → (SimpleGraph.incident H v.1) ≃ Fin 3)
    (X : Finset (PetersenExpansionVertex S)) (a b : V)
    (he : s(a, b) ∈ H.edgeFinset) (ha : a ∈ S) :
    incidentOfPair H (⟨b, he⟩ : {x : V // s(a, x) ∈ H.edgeFinset}) ∈
        poleDisagreementEdges H S pi X ⟨a, ha⟩ ↔
      (attachAt H S pi b
          (⟨a, by rwa [Sym2.eq_swap]⟩ :
            {x : V // s(b, x) ∈ H.edgeFinset}) ∈ X ↔
        a ∉ expansionProjectedShore S X) := by
  have hinc : incidentRevPair H
      (⟨a, by rwa [Sym2.eq_swap]⟩ :
        {x : V // s(b, x) ∈ H.edgeFinset}) =
      incidentOfPair H
        (⟨b, he⟩ : {x : V // s(a, x) ∈ H.edgeFinset}) := by
    apply Subtype.ext
    rfl
  rw [poleDisagreementEdges, Finset.mem_filter]
  simp only [Finset.mem_univ, true_and]
  rw [attachAt_of_mem H S pi ha, hinc,
    mem_expansionProjectedShore_of_mem S X a ha]
  simp only [decide_eq_true_eq]

/-- If a projected base edge crosses but its attachment realization does not,
one endpoint supplies a terminal-disagreement charge carrying the same base
edge identity. -/
private lemma exists_poleDisagreement_of_projected_boundary
    {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (S : Finset V)
    (pi : (v : {x : V // x ∈ S}) → (SimpleGraph.incident H v.1) ≃ Fin 3)
    (X : Finset (PetersenExpansionVertex S)) (a b : V)
    (he : s(a, b) ∈ H.edgeFinset)
    (hbase : s(a, b) ∈ SimpleGraph.edgeBoundary H (expansionProjectedShore S X))
    (hexp : s(attachAt H S pi b
          (⟨a, by rwa [Sym2.eq_swap]⟩ :
            {x : V // s(b, x) ∈ H.edgeFinset}),
        attachAt H S pi a
          (⟨b, he⟩ : {x : V // s(a, x) ∈ H.edgeFinset})) ∉
        SimpleGraph.edgeBoundary (petersenExpansion H S pi) X) :
    ∃ vS : {x : V // x ∈ S}, ∃ e : SimpleGraph.incident H vS.1,
      e ∈ poleDisagreementEdges H S pi X vS ∧ e.1 = s(a, b) := by
  let xa := attachAt H S pi b
    (⟨a, by rwa [Sym2.eq_swap]⟩ :
      {x : V // s(b, x) ∈ H.edgeFinset})
  let xb := attachAt H S pi a
    (⟨b, he⟩ : {x : V // s(a, x) ∈ H.edgeFinset})
  have hbaseXor :=
    (pair_mem_boundary_iff H (expansionProjectedShore S X) a b he).mp hbase
  have hedge : s(xa, xb) ∈ (petersenExpansion H S pi).edgeFinset := by
    exact explicitExpansionEdge_mem H S pi a b he
  have hsame : xa ∈ X ↔ xb ∈ X := by
    have hnotXor : ¬((xa ∈ X ∧ xb ∉ X) ∨ (xb ∈ X ∧ xa ∉ X)) := by
      exact fun h => hexp ((pair_mem_boundary_iff
        (petersenExpansion H S pi) X xa xb hedge).mpr h)
    constructor
    · intro hxa
      by_contra hxb
      exact hnotXor (Or.inl ⟨hxa, hxb⟩)
    · intro hxb
      by_contra hxa
      exact hnotXor (Or.inr ⟨hxb, hxa⟩)
  have hdiff :
      (xa ∈ X ↔ a ∉ expansionProjectedShore S X) ∨
      (xb ∈ X ↔ b ∉ expansionProjectedShore S X) := by
    rcases hbaseXor with ⟨ha, hb⟩ | ⟨hb, ha⟩
    · by_cases hxa : xa ∈ X
      · right
        constructor
        · intro _
          exact hb
        · intro _
          exact hsame.mp hxa
      · left
        constructor
        · exact fun h => (hxa h).elim
        · exact fun h => (h ha).elim
    · by_cases hxb : xb ∈ X
      · left
        constructor
        · intro _
          exact ha
        · intro _
          exact hsame.mpr hxb
      · right
        constructor
        · exact fun h => (hxb h).elim
        · exact fun h => (h hb).elim
  rcases hdiff with haDiff | hbDiff
  · by_cases ha : a ∈ S
    · let vS : {x : V // x ∈ S} := ⟨a, ha⟩
      let e : SimpleGraph.incident H vS.1 := incidentOfPair H
        (⟨b, he⟩ : {x : V // s(a, x) ∈ H.edgeFinset})
      refine ⟨vS, e, ?_, rfl⟩
      exact (incidentOfPair_mem_poleDisagreementEdges_iff
        H S pi X a b he ha).mpr haDiff
    · have hproj := mem_expansionProjectedShore_of_notMem S X a ha
      have hxa : xa = PetersenExpansionVertex.base ⟨a, ha⟩ := by
        exact attachAt_of_notMem H S pi ha
      have hsameSide : xa ∈ X ↔ a ∈ expansionProjectedShore S X := by
        rw [hxa]
        exact hproj.symm
      by_cases hside : xa ∈ X
      · exact ((haDiff.mp hside) (hsameSide.mp hside)).elim
      · have hnotProjected : a ∉ expansionProjectedShore S X := by
          exact fun h => hside (hsameSide.mpr h)
        exact (hside (haDiff.mpr hnotProjected)).elim
  · by_cases hb : b ∈ S
    · have heba : s(b, a) ∈ H.edgeFinset := by rwa [Sym2.eq_swap]
      let vS : {x : V // x ∈ S} := ⟨b, hb⟩
      let e : SimpleGraph.incident H vS.1 := incidentOfPair H
        (⟨a, heba⟩ : {x : V // s(b, x) ∈ H.edgeFinset})
      refine ⟨vS, e, ?_, Sym2.eq_swap⟩
      exact (incidentOfPair_mem_poleDisagreementEdges_iff
        H S pi X b a heba hb).mpr hbDiff
    · have hproj := mem_expansionProjectedShore_of_notMem S X b hb
      have hxb : xb = PetersenExpansionVertex.base ⟨b, hb⟩ := by
        exact attachAt_of_notMem H S pi hb
      have hsameSide : xb ∈ X ↔ b ∈ expansionProjectedShore S X := by
        rw [hxb]
        exact hproj.symm
      by_cases hside : xb ∈ X
      · exact ((hbDiff.mp hside) (hsameSide.mp hside)).elim
      · have hnotProjected : b ∉ expansionProjectedShore S X := by
          exact fun h => hside (hsameSide.mpr h)
        exact (hside (hbDiff.mpr hnotProjected)).elim

private lemma poleDisagreementEdges_card {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (S : Finset V)
    (pi : (v : {x : V // x ∈ S}) → (SimpleGraph.incident H v.1) ≃ Fin 3)
    (X : Finset (PetersenExpansionVertex S)) (vS : {x : V // x ∈ S}) :
    (poleDisagreementEdges H S pi X vS).card =
      min (((poleSection X vS) ∩ petersenPoleTerminals).card)
        (3 - ((poleSection X vS) ∩ petersenPoleTerminals).card) := by
  let Y := poleSection X vS
  let A := poleDisagreementEdges H S pi X vS
  let B := (Finset.univ : Finset (Fin 3)).filter (fun j =>
    decide ((poleTerminal j ∈ Y) ↔
      ¬ 2 ≤ (Y ∩ petersenPoleTerminals).card))
  let e : (A : Set (SimpleGraph.incident H vS.1)) ≃ (B : Set (Fin 3)) :=
    { toFun := fun x => ⟨pi vS x.1, by
        have hx := (Finset.mem_filter.mp x.2).2
        apply Finset.mem_filter.mpr
        refine ⟨Finset.mem_univ _, ?_⟩
        simpa [A, B, Y, poleDisagreementEdges, poleSection] using hx⟩
      invFun := fun j => ⟨(pi vS).symm j.1, by
        have hj := (Finset.mem_filter.mp j.2).2
        apply Finset.mem_filter.mpr
        refine ⟨Finset.mem_univ _, ?_⟩
        simpa [A, B, Y, poleDisagreementEdges, poleSection] using hj⟩
      left_inv := fun x => by
        apply Subtype.ext
        exact (pi vS).symm_apply_apply x.1
      right_inv := fun j => by
        apply Subtype.ext
        exact (pi vS).apply_symm_apply j.1 }
  calc
    A.card = Fintype.card A := (Fintype.card_coe A).symm
    _ = Fintype.card B := Fintype.card_congr e
    _ = B.card := Fintype.card_coe B
    _ = min ((Y ∩ petersenPoleTerminals).card)
        (3 - (Y ∩ petersenPoleTerminals).card) :=
      petersenPole_terminal_disagreement_count Y

private def allPoleDisagreements {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (S : Finset V)
    (pi : (v : {x : V // x ∈ S}) → (SimpleGraph.incident H v.1) ≃ Fin 3)
    (X : Finset (PetersenExpansionVertex S)) :
    Finset ((vS : {x : V // x ∈ S}) × SimpleGraph.incident H vS.1) :=
  (Finset.univ : Finset {x : V // x ∈ S}).sigma
    (poleDisagreementEdges H S pi X)

private lemma exists_allPoleDisagreement_of_expansionEdge_not_boundary
    {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (S : Finset V)
    (pi : (v : {x : V // x ∈ S}) → (SimpleGraph.incident H v.1) ≃ Fin 3)
    (X : Finset (PetersenExpansionVertex S))
    (e : {q : Sym2 V // q ∈ H.edgeFinset})
    (hbase : e.1 ∈ SimpleGraph.edgeBoundary H (expansionProjectedShore S X))
    (hexp : expansionEdge H S pi e ∉
      SimpleGraph.edgeBoundary (petersenExpansion H S pi) X) :
    ∃ d : (vS : {x : V // x ∈ S}) × SimpleGraph.incident H vS.1,
      d ∈ allPoleDisagreements H S pi X ∧ d.2.1 = e.1 := by
  classical
  let a := Classical.choose (sym2_exists e.1)
  let hb := Classical.choose_spec (sym2_exists e.1)
  let b := Classical.choose hb
  have hab : e.1 = s(a, b) := Classical.choose_spec hb
  have he : s(a, b) ∈ H.edgeFinset := by
    rw [← hab]
    exact e.2
  have hbasePair : s(a, b) ∈
      SimpleGraph.edgeBoundary H (expansionProjectedShore S X) := by
    rwa [← hab]
  have hexpPair : s(attachAt H S pi b
        (⟨a, by rwa [Sym2.eq_swap]⟩ :
          {x : V // s(b, x) ∈ H.edgeFinset}),
      attachAt H S pi a
        (⟨b, he⟩ : {x : V // s(a, x) ∈ H.edgeFinset})) ∉
      SimpleGraph.edgeBoundary (petersenExpansion H S pi) X := by
    simpa only [expansionEdge, a, hb, b] using hexp
  obtain ⟨vS, e0, he0, he0val⟩ :=
    exists_poleDisagreement_of_projected_boundary
      H S pi X a b he hbasePair hexpPair
  refine ⟨⟨vS, e0⟩, ?_, he0val.trans hab.symm⟩
  exact Finset.mem_sigma.mpr ⟨Finset.mem_univ _, he0⟩

private def allEmbeddedPoleBoundaries {V : Type*} [DecidableEq V]
    (S : Finset V) (X : Finset (PetersenExpansionVertex S)) :
    Finset (Sym2 (PetersenExpansionVertex S)) :=
  (Finset.univ : Finset {x : V // x ∈ S}).biUnion
    (embeddedPoleBoundary X)

/-- An attachment edge realizing a base edge is never an internal edge of an
expanded Petersen pole. -/
private lemma expansionEdge_not_mem_allEmbeddedPoleBoundaries
    {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (S : Finset V)
    (pi : (v : {x : V // x ∈ S}) → (SimpleGraph.incident H v.1) ≃ Fin 3)
    (X : Finset (PetersenExpansionVertex S))
    (e : {q : Sym2 V // q ∈ H.edgeFinset}) :
    expansionEdge H S pi e ∉ allEmbeddedPoleBoundaries S X := by
  intro he
  obtain ⟨vS, _hvS, hevS⟩ := Finset.mem_biUnion.mp he
  obtain ⟨localEdge, _hlocal, heq⟩ := Finset.mem_image.mp hevS
  induction localEdge using Sym2.ind with
  | h u w =>
      have hlocalMap :
          Sym2.map (expansionOrigin (S := S))
              (poleEdgeEmbedding vS s(u, w)) = s(vS.1, vS.1) := by
        simp only [poleEdgeEmbedding, Sym2.map_mk, expansionOrigin]
      have hedgeDiag : e.1 = s(vS.1, vS.1) := by
        rw [← expansionEdge_origin H S pi e, ← heq]
        exact hlocalMap
      have hdiag : e.1.IsDiag := by
        rw [hedgeDiag]
        exact Sym2.mk_isDiag_iff.mpr rfl
      exact SimpleGraph.not_isDiag_of_mem_edgeFinset e.2 hdiag

private lemma embeddedPoleBoundary_disjoint {V : Type*}
    [DecidableEq V] {S : Finset V} (X : Finset (PetersenExpansionVertex S))
    (vS wS : {x : V // x ∈ S}) (hvw : vS ≠ wS) :
    Disjoint (embeddedPoleBoundary X vS) (embeddedPoleBoundary X wS) := by
  rw [Finset.disjoint_left]
  intro edge hev hew
  obtain ⟨ev, _hev, hveq⟩ := Finset.mem_image.mp hev
  obtain ⟨ew, _hew, hweq⟩ := Finset.mem_image.mp hew
  induction ev using Sym2.ind with
  | h a b =>
      induction ew using Sym2.ind with
      | h c d =>
          simp only [poleEdgeEmbedding, Sym2.map_mk] at hveq hweq
          have heq : s(PetersenExpansionVertex.pole vS a,
              PetersenExpansionVertex.pole vS b) =
              s(PetersenExpansionVertex.pole wS c,
                PetersenExpansionVertex.pole wS d) := hveq.trans hweq.symm
          rcases Sym2.eq_iff.mp heq with h | h
          · exact hvw (PetersenExpansionVertex.pole.inj h.1).1
          · exact hvw (PetersenExpansionVertex.pole.inj h.1).1

private lemma allEmbeddedPoleBoundaries_card {V : Type*}
    [DecidableEq V] {S : Finset V} (X : Finset (PetersenExpansionVertex S)) :
    (allEmbeddedPoleBoundaries S X).card =
      ∑ vS : {x : V // x ∈ S},
        (SimpleGraph.edgeBoundary petersenThreePole (poleSection X vS)).card := by
  rw [allEmbeddedPoleBoundaries, Finset.card_biUnion]
  · apply Finset.sum_congr rfl
    intro vS _
    exact embeddedPoleBoundary_card X vS
  · intro vS _ wS _ hvw
    exact embeddedPoleBoundary_disjoint X vS wS hvw

private lemma allEmbeddedPoleBoundaries_subset {V : Type*} [Fintype V]
    [DecidableEq V] (H : SimpleGraph V) [DecidableRel H.Adj]
    (S : Finset V)
    (pi : (v : {x : V // x ∈ S}) → (SimpleGraph.incident H v.1) ≃ Fin 3)
    (X : Finset (PetersenExpansionVertex S)) :
    allEmbeddedPoleBoundaries S X ⊆ SimpleGraph.edgeBoundary (petersenExpansion H S pi) X := by
  intro edge hedge
  obtain ⟨vS, _hvS, hevS⟩ := Finset.mem_biUnion.mp hedge
  exact embeddedPoleBoundary_subset H S pi X vS hevS

private lemma allPoleDisagreements_card_le_internal {V : Type*} [Fintype V]
    [DecidableEq V] (H : SimpleGraph V) [DecidableRel H.Adj]
    (S : Finset V)
    (pi : (v : {x : V // x ∈ S}) → (SimpleGraph.incident H v.1) ≃ Fin 3)
    (X : Finset (PetersenExpansionVertex S)) :
    (allPoleDisagreements H S pi X).card ≤
      (allEmbeddedPoleBoundaries S X).card := by
  rw [allPoleDisagreements, Finset.card_sigma,
    allEmbeddedPoleBoundaries_card]
  apply Finset.sum_le_sum
  intro vS _
  rw [poleDisagreementEdges_card]
  exact petersenThreePole_minority_terminal_le_internal_boundary_all
    (poleSection X vS)

/-- The majority projection does not increase a cut.  Crossing attachment
edges pay directly; a noncrossing attachment whose base edge crosses is
charged to a terminal disagreement, and all such disagreements are paid for
by pairwise disjoint internal pole-boundary edges. -/
lemma projected_boundary_card_le_expansion_boundary
    {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (S : Finset V)
    (pi : (v : {x : V // x ∈ S}) → (SimpleGraph.incident H v.1) ≃ Fin 3)
    (X : Finset (PetersenExpansionVertex S)) :
    (SimpleGraph.edgeBoundary H (expansionProjectedShore S X)).card ≤
      (SimpleGraph.edgeBoundary (petersenExpansion H S pi) X).card := by
  classical
  let P : Finset {e : Sym2 V // e ∈ H.edgeFinset} :=
    H.edgeFinset.attach.filter fun e =>
      e.1 ∈ SimpleGraph.edgeBoundary H (expansionProjectedShore S X)
  let A := P.filter fun e =>
    expansionEdge H S pi e ∈ SimpleGraph.edgeBoundary (petersenExpansion H S pi) X
  let D := P.filter fun e =>
    expansionEdge H S pi e ∉ SimpleGraph.edgeBoundary (petersenExpansion H S pi) X
  let I := allEmbeddedPoleBoundaries S X
  let R := SimpleGraph.edgeBoundary (petersenExpansion H S pi) X \ I
  have hPcard : P.card =
      (SimpleGraph.edgeBoundary H (expansionProjectedShore S X)).card := by
    dsimp only [P]
    rw [Finset.filter_attach', Finset.card_map, Finset.card_attach]
    congr 1
    ext e
    simp only [Finset.mem_filter]
    constructor
    · rintro ⟨_he, ⟨_he', hboundary⟩⟩
      exact hboundary
    · intro h
      exact ⟨(Finset.mem_filter.mp h).1,
        ⟨(Finset.mem_filter.mp h).1, h⟩⟩
  have hsplit : A.card + D.card = P.card := by
    simpa only [A, D] using
      (Finset.card_filter_add_card_filter_not (fun e =>
        expansionEdge H S pi e ∈ SimpleGraph.edgeBoundary (petersenExpansion H S pi) X))
  have hA : A.card ≤ R.card := by
    let imageA := A.image (expansionEdge H S pi)
    have himageCard : imageA.card = A.card := by
      exact Finset.card_image_of_injective A
        (expansionEdge_injective H S pi)
    rw [← himageCard]
    apply Finset.card_le_card
    intro edge hedge
    obtain ⟨e, heA, rfl⟩ := Finset.mem_image.mp hedge
    have hcross := (Finset.mem_filter.mp heA).2
    apply Finset.mem_sdiff.mpr
    exact ⟨hcross,
      expansionEdge_not_mem_allEmbeddedPoleBoundaries H S pi X e⟩
  have hcharge (e : {q : Sym2 V // q ∈ H.edgeFinset}) (heD : e ∈ D) :
      ∃ d : (vS : {x : V // x ∈ S}) × SimpleGraph.incident H vS.1,
        d ∈ allPoleDisagreements H S pi X ∧ d.2.1 = e.1 := by
    have heP := (Finset.mem_filter.mp heD).1
    have hbase := (Finset.mem_filter.mp heP).2
    have hnot := (Finset.mem_filter.mp heD).2
    exact exists_allPoleDisagreement_of_expansionEdge_not_boundary
      H S pi X e hbase hnot
  let charge : (e : {q : {q : Sym2 V // q ∈ H.edgeFinset} // q ∈ D}) →
      ((vS : {x : V // x ∈ S}) × SimpleGraph.incident H vS.1) :=
    fun e => Classical.choose (hcharge e.1 e.2)
  have charge_spec
      (e : {q : {q : Sym2 V // q ∈ H.edgeFinset} // q ∈ D}) :
      charge e ∈ allPoleDisagreements H S pi X ∧
        (charge e).2.1 = e.1.1 := by
    exact Classical.choose_spec (hcharge e.1 e.2)
  have hchargeInjective : Function.Injective charge := by
    intro e f hef
    apply Subtype.ext
    apply Subtype.ext
    exact (charge_spec e).2.symm.trans
      ((congrArg (fun d => d.2.1) hef).trans (charge_spec f).2)
  have hD : D.card ≤ (allPoleDisagreements H S pi X).card := by
    let imageD := D.attach.image charge
    have himageCard : imageD.card = D.card := by
      dsimp only [imageD]
      rw [Finset.card_image_of_injective _ hchargeInjective,
        Finset.card_attach]
    rw [← himageCard]
    apply Finset.card_le_card
    intro d hd
    obtain ⟨e, _he, rfl⟩ := Finset.mem_image.mp hd
    exact (charge_spec e).1
  have hdisagreements : (allPoleDisagreements H S pi X).card ≤ I.card := by
    exact allPoleDisagreements_card_le_internal H S pi X
  have hdecomp : R.card + I.card =
      (SimpleGraph.edgeBoundary (petersenExpansion H S pi) X).card := by
    exact Finset.card_sdiff_add_card_eq_card
      (allEmbeddedPoleBoundaries_subset H S pi X)
  omega

private lemma anchor_card_of_incident_equiv {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (a : V)
    (p : (SimpleGraph.incident H a) ≃ Fin 3) : (anchorAttach H a).card = 3 := by
  have hbij : SimpleGraph.incident H a =
      (Finset.univ.filter (fun y : V => s(a, y) ∈ H.edgeFinset)).image
        (fun y : V => s(a, y)) := by
    ext e
    simp only [SimpleGraph.incident, Finset.mem_filter, Finset.mem_image, Finset.mem_univ,
      true_and]
    constructor
    · rintro ⟨he, hmem⟩
      obtain ⟨y, hy⟩ := Sym2.mem_iff_exists.mp hmem
      exact ⟨y, by rw [← hy]; exact he, hy.symm⟩
    · rintro ⟨y, hy, rfl⟩
      exact ⟨hy, Sym2.mem_mk_left _ _⟩
  have hcard :
      (Finset.univ.filter (fun y : V => s(a, y) ∈ H.edgeFinset)).card =
        (SimpleGraph.incident H a).card := by
    rw [hbij, Finset.card_image_of_injOn]
    intro y1 hy1 y2 hy2 hEq
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hy1 hy2
    rcases Sym2.eq_iff.mp hEq with ⟨-, hy⟩ | ⟨hya, hyb⟩
    · exact hy
    · exact absurd hyb (not_diag_of_anchor H hy1)
  rw [card_anchorAttach, hcard]
  calc
    (SimpleGraph.incident H a).card = Fintype.card (SimpleGraph.incident H a) :=
      (Fintype.card_coe (SimpleGraph.incident H a)).symm
    _ = Fintype.card (Fin 3) := Fintype.card_congr p
    _ = 3 := by simp

def poleFiber {V : Type*} [DecidableEq V]
    {S : Finset V} (vS : {x : V // x ∈ S}) :
    Finset (PetersenExpansionVertex S) :=
  (Finset.univ : Finset (Fin 9)).image (fun u => .pole vS u)

private def poleAttachmentEdges {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (S : Finset V)
    (pi : (v : {x : V // x ∈ S}) -> (SimpleGraph.incident H v.1) ≃ Fin 3)
    (vS : {x : V // x ∈ S}) : Finset (Sym2 (PetersenExpansionVertex S)) :=
  (anchorAttach H vS.1).image (fun r =>
    s(.pole vS (poleTerminal (pi vS (incidentOfPair H r))),
      attachAt H S pi vS.1 r))

private lemma boundary_poleFiber {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (S : Finset V)
    (pi : (v : {x : V // x ∈ S}) -> (SimpleGraph.incident H v.1) ≃ Fin 3)
    (vS : {x : V // x ∈ S}) :
    SimpleGraph.edgeBoundary (petersenExpansion H S pi) (poleFiber vS) =
      poleAttachmentEdges H S pi vS := by
  classical
  ext edge
  constructor
  · intro hedge
    obtain ⟨hedgeG, x, hx, y, hy, rfl⟩ := Finset.mem_filter.mp hedge
    obtain ⟨u, _hu, hxu⟩ := Finset.mem_image.mp hx
    subst x
    have hadj : (petersenExpansion H S pi).Adj (.pole vS u) y :=
      edgeFinset_mem_adj _ hedgeG
    have hyn (t : Fin 9) : y ≠ PetersenExpansionVertex.pole vS t := by
      intro hyt
      apply hy
      exact Finset.mem_image.mpr ⟨t, Finset.mem_univ _, hyt.symm⟩
    obtain ⟨r, hterminal, hry⟩ :=
      exists_attachAt_of_adj_pole H S pi vS u hadj hyn
    apply Finset.mem_image.mpr
    refine ⟨r, mem_anchorAttach H vS.1 r, ?_⟩
    rw [hterminal, hry]
  · intro hedge
    obtain ⟨r, _hr, rfl⟩ := Finset.mem_image.mp hedge
    apply Finset.mem_filter.mpr
    refine ⟨adj_mem_edgeFinset _
      (adj_pole_attachAt H S pi vS
        (poleTerminal (pi vS (incidentOfPair H r))) r rfl), ?_⟩
    refine ⟨.pole vS (poleTerminal (pi vS (incidentOfPair H r))), ?_,
      attachAt H S pi vS.1 r, ?_, rfl⟩
    · exact Finset.mem_image.mpr ⟨_, Finset.mem_univ _, rfl⟩
    · intro hmem
      obtain ⟨t, _ht, heq⟩ := Finset.mem_image.mp hmem
      exact attachAt_ne_pole H S pi r vS rfl t heq.symm

private lemma poleAttachmentEdges_card {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (S : Finset V)
    (pi : (v : {x : V // x ∈ S}) -> (SimpleGraph.incident H v.1) ≃ Fin 3)
    (vS : {x : V // x ∈ S}) :
    (poleAttachmentEdges H S pi vS).card = 3 := by
  rw [poleAttachmentEdges, Finset.card_image_of_injOn,
    anchor_card_of_incident_equiv H vS.1 (pi vS)]
  intro r1 _hr1 r2 _hr2 hEq
  rcases Sym2.eq_iff.mp hEq with h | h
  · exact Subtype.ext (attachAt_injective H S pi h.2)
  · exact (attachAt_ne_pole H S pi r1 vS rfl _ h.2).elim

/-- Attachment edges whose terminal in a fixed pole lies on `X`. -/
private def selectedPoleAttachmentEdges {V : Type*} [Fintype V]
    [DecidableEq V] (H : SimpleGraph V) [DecidableRel H.Adj]
    (S : Finset V)
    (pi : (v : {x : V // x ∈ S}) -> (SimpleGraph.incident H v.1) ≃ Fin 3)
    (X : Finset (PetersenExpansionVertex S))
    (vS : {x : V // x ∈ S}) :
    Finset (Sym2 (PetersenExpansionVertex S)) :=
  ((anchorAttach H vS.1).filter fun r =>
      PetersenExpansionVertex.pole vS
        (poleTerminal (pi vS (incidentOfPair H r))) ∈ X).image fun r =>
    s(PetersenExpansionVertex.pole vS
        (poleTerminal (pi vS (incidentOfPair H r))),
      attachAt H S pi vS.1 r)

private lemma selectedPoleAttachmentEdges_card {V : Type*} [Fintype V]
    [DecidableEq V] (H : SimpleGraph V) [DecidableRel H.Adj]
    (S : Finset V)
    (pi : (v : {x : V // x ∈ S}) -> (SimpleGraph.incident H v.1) ≃ Fin 3)
    (X : Finset (PetersenExpansionVertex S))
    (vS : {x : V // x ∈ S}) :
    (selectedPoleAttachmentEdges H S pi X vS).card =
      ((poleSection X vS) ∩ petersenPoleTerminals).card := by
  let A := (anchorAttach H vS.1).filter fun r =>
    PetersenExpansionVertex.pole vS
      (poleTerminal (pi vS (incidentOfPair H r))) ∈ X
  let T := (Finset.univ : Finset (Fin 3)).filter fun j =>
    poleTerminal j ∈ poleSection X vS
  have himage : (selectedPoleAttachmentEdges H S pi X vS).card = A.card := by
    rw [selectedPoleAttachmentEdges, Finset.card_image_of_injOn]
    intro r1 hr1 r2 hr2 hEq
    rcases Sym2.eq_iff.mp hEq with h | h
    · exact Subtype.ext (attachAt_injective H S pi h.2)
    · exact (attachAt_ne_pole H S pi r1 vS rfl _ h.2).elim
  have hAT : A.card = T.card := by
    apply Finset.card_bij
        (fun r _hr => pi vS (incidentOfPair H r))
    · intro r hr
      apply Finset.mem_filter.mpr
      refine ⟨Finset.mem_univ _, ?_⟩
      have hrX := (Finset.mem_filter.mp hr).2
      simpa [poleSection] using hrX
    · intro r1 hr1 r2 hr2 hEq
      have hinc := (pi vS).injective hEq
      have hedge : s(vS.1, (r1 : V)) = s(vS.1, (r2 : V)) :=
        congrArg Subtype.val hinc
      rcases Sym2.eq_iff.mp hedge with h | h
      · exact Subtype.ext h.2
      · exact ((not_diag_of_anchor H r1.2) h.2).elim
    · intro j hj
      let e : SimpleGraph.incident H vS.1 := (pi vS).symm j
      obtain ⟨y, hy⟩ :=
        Sym2.mem_iff_exists.mp (Finset.mem_filter.mp e.2).2
      have hey : s(vS.1, y) ∈ H.edgeFinset := by
        rw [← hy]
        exact (Finset.mem_filter.mp e.2).1
      let r : {x : V // s(vS.1, x) ∈ H.edgeFinset} := ⟨y, hey⟩
      have hinc : incidentOfPair H r = e := by
        apply Subtype.ext
        exact hy.symm
      have hjX : PetersenExpansionVertex.pole vS (poleTerminal j) ∈ X := by
        have := (Finset.mem_filter.mp hj).2
        simpa [poleSection] using this
      have hrA : r ∈ A := by
        apply Finset.mem_filter.mpr
        refine ⟨mem_anchorAttach H vS.1 r, ?_⟩
        rw [hinc, Equiv.apply_symm_apply]
        exact hjX
      refine ⟨r, hrA, ?_⟩
      rw [hinc, Equiv.apply_symm_apply]
  have hT : T.card =
      ((poleSection X vS) ∩ petersenPoleTerminals).card := by
    apply Finset.card_bij (fun j _hj => poleTerminal j)
    · intro j hj
      apply Finset.mem_inter.mpr
      refine ⟨(Finset.mem_filter.mp hj).2, ?_⟩
      rcases poleTerminal_trichotomy j with h | h | h <;>
        simp [h, petersenPoleTerminals]
    · intro j1 hj1 j2 hj2 hEq
      exact poleTerminal_injective hEq
    · intro u hu
      have huTerm := (Finset.mem_inter.mp hu).2
      simp only [petersenPoleTerminals, Finset.mem_insert,
        Finset.mem_singleton] at huTerm
      rcases huTerm with h | h | h
      · subst u
        refine ⟨0, ?_, by simp [poleTerminal]⟩
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          (Finset.mem_inter.mp hu).1⟩
      · subst u
        refine ⟨1, ?_, by simp [poleTerminal]⟩
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          (Finset.mem_inter.mp hu).1⟩
      · subst u
        refine ⟨2, ?_, by simp [poleTerminal]⟩
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          (Finset.mem_inter.mp hu).1⟩
  omega

private lemma selectedPoleAttachmentEdges_subset_boundary
    {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (S : Finset V)
    (pi : (v : {x : V // x ∈ S}) -> (SimpleGraph.incident H v.1) ≃ Fin 3)
    (X : Finset (PetersenExpansionVertex S))
    (vS : {x : V // x ∈ S}) (hX : X ⊆ poleFiber vS) :
    selectedPoleAttachmentEdges H S pi X vS ⊆
      SimpleGraph.edgeBoundary (petersenExpansion H S pi) X := by
  intro edge hedge
  obtain ⟨r, hr, rfl⟩ := Finset.mem_image.mp hedge
  have hsource := (Finset.mem_filter.mp hr).2
  have htarget : attachAt H S pi vS.1 r ∉ X := by
    intro htX
    obtain ⟨u, _hu, heq⟩ := Finset.mem_image.mp (hX htX)
    exact attachAt_ne_pole H S pi r vS rfl u heq.symm
  apply Finset.mem_filter.mpr
  refine ⟨adj_mem_edgeFinset _
      (adj_pole_attachAt H S pi vS
        (poleTerminal (pi vS (incidentOfPair H r))) r rfl), ?_⟩
  exact ⟨PetersenExpansionVertex.pole vS
      (poleTerminal (pi vS (incidentOfPair H r))),
    hsource, attachAt H S pi vS.1 r, htarget, rfl⟩

private lemma embeddedPoleBoundary_disjoint_selectedAttachments
    {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (S : Finset V)
    (pi : (v : {x : V // x ∈ S}) -> (SimpleGraph.incident H v.1) ≃ Fin 3)
    (X : Finset (PetersenExpansionVertex S))
    (vS : {x : V // x ∈ S}) :
    Disjoint (embeddedPoleBoundary X vS)
      (selectedPoleAttachmentEdges H S pi X vS) := by
  rw [Finset.disjoint_left]
  intro edge hint hatt
  obtain ⟨localEdge, _hlocal, hintEq⟩ := Finset.mem_image.mp hint
  obtain ⟨r, _hr, hattEq⟩ := Finset.mem_image.mp hatt
  induction localEdge using Sym2.ind with
  | h u w =>
      simp only [poleEdgeEmbedding, Sym2.map_mk] at hintEq
      have heq := hintEq.trans hattEq.symm
      rcases Sym2.eq_iff.mp heq with h | h
      · exact attachAt_ne_pole H S pi r vS rfl w h.2.symm
      · exact attachAt_ne_pole H S pi r vS rfl u h.1.symm

private lemma boundary_three_of_subset_poleFiber
    {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (S : Finset V)
    (pi : (v : {x : V // x ∈ S}) -> (SimpleGraph.incident H v.1) ≃ Fin 3)
    (X : Finset (PetersenExpansionVertex S))
    (vS : {x : V // x ∈ S})
    (hsection : (poleSection X vS).Nonempty)
    (hpartial : (poleSection X vS).card < 9)
    (hX : X ⊆ poleFiber vS) :
    3 ≤ (SimpleGraph.edgeBoundary (petersenExpansion H S pi) X).card := by
  let I := embeddedPoleBoundary X vS
  let A := selectedPoleAttachmentEdges H S pi X vS
  have hlocal := petersenThreePole_partial_boundary_plus_terminals_three
    (poleSection X vS) (Finset.card_pos.mpr hsection) hpartial
  have hIcard : I.card =
      (SimpleGraph.edgeBoundary petersenThreePole (poleSection X vS)).card :=
    embeddedPoleBoundary_card X vS
  have hAcard : A.card =
      ((poleSection X vS) ∩ petersenPoleTerminals).card :=
    selectedPoleAttachmentEdges_card H S pi X vS
  have hdisjoint : Disjoint I A :=
    embeddedPoleBoundary_disjoint_selectedAttachments H S pi X vS
  have hunionCard : (I ∪ A).card = I.card + A.card := by
    exact Finset.card_union_of_disjoint hdisjoint
  have hunionSubset : I ∪ A ⊆ SimpleGraph.edgeBoundary (petersenExpansion H S pi) X :=
    Finset.union_subset (embeddedPoleBoundary_subset H S pi X vS)
      (selectedPoleAttachmentEdges_subset_boundary H S pi X vS hX)
  have hle := Finset.card_le_card hunionSubset
  omega

private lemma boundary_three_of_projected_empty
    {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (S : Finset V)
    (pi : (v : {x : V // x ∈ S}) -> (SimpleGraph.incident H v.1) ≃ Fin 3)
    (X : Finset (PetersenExpansionVertex S)) (hX : X.Nonempty)
    (hprojected : expansionProjectedShore S X = ∅) :
    3 ≤ (SimpleGraph.edgeBoundary (petersenExpansion H S pi) X).card := by
  by_contra hsmall
  have hboundarySmall :
      (SimpleGraph.edgeBoundary (petersenExpansion H S pi) X).card < 3 := by omega
  obtain ⟨x, hx⟩ := hX
  cases x with
  | base wS =>
      have hwProjected : wS.1 ∈ expansionProjectedShore S X :=
        (mem_expansionProjectedShore_of_notMem
          S X wS.1 wS.2).mpr hx
      rw [hprojected] at hwProjected
      simp at hwProjected
  | pole vS u =>
      have hvProjected : vS.1 ∉ expansionProjectedShore S X := by
        rw [hprojected]
        simp
      have hvSection : (poleSection X vS).Nonempty := by
        refine ⟨u, ?_⟩
        simp [poleSection, hx]
      have hvPartial := poleSection_card_lt_nine_of_not_mem_projected
        S X vS hvProjected
      have hXfiber : X ⊆ poleFiber vS := by
        intro y hy
        cases y with
        | base wS =>
            have hwProjected : wS.1 ∈ expansionProjectedShore S X :=
              (mem_expansionProjectedShore_of_notMem
                S X wS.1 wS.2).mpr hy
            rw [hprojected] at hwProjected
            simp at hwProjected
        | pole wS t =>
            by_cases hwv : wS = vS
            · subst wS
              exact Finset.mem_image.mpr ⟨t, Finset.mem_univ _, rfl⟩
            · have hwProjected : wS.1 ∉ expansionProjectedShore S X := by
                rw [hprojected]
                simp
              have hwSection : (poleSection X wS).Nonempty := by
                refine ⟨t, ?_⟩
                simp [poleSection, hy]
              have hwPartial := poleSection_card_lt_nine_of_not_mem_projected
                S X wS hwProjected
              have hvTwo := petersenThreePole_partial_boundary_two
                (poleSection X vS) (Finset.card_pos.mpr hvSection) hvPartial
              have hwTwo := petersenThreePole_partial_boundary_two
                (poleSection X wS) (Finset.card_pos.mpr hwSection) hwPartial
              let Iv := embeddedPoleBoundary X vS
              let Iw := embeddedPoleBoundary X wS
              have hvCard : Iv.card =
                  (SimpleGraph.edgeBoundary petersenThreePole (poleSection X vS)).card :=
                embeddedPoleBoundary_card X vS
              have hwCard : Iw.card =
                  (SimpleGraph.edgeBoundary petersenThreePole (poleSection X wS)).card :=
                embeddedPoleBoundary_card X wS
              have hdisjoint : Disjoint Iv Iw :=
                embeddedPoleBoundary_disjoint X vS wS
                  (fun h => hwv h.symm)
              have hunionCard : (Iv ∪ Iw).card = Iv.card + Iw.card :=
                Finset.card_union_of_disjoint hdisjoint
              have hunionSubset : Iv ∪ Iw ⊆
                  SimpleGraph.edgeBoundary (petersenExpansion H S pi) X :=
                Finset.union_subset
                  (embeddedPoleBoundary_subset H S pi X vS)
                  (embeddedPoleBoundary_subset H S pi X wS)
              have hle := Finset.card_le_card hunionSubset
              omega
      exact hsmall (boundary_three_of_subset_poleFiber
        H S pi X vS hvSection hvPartial hXfiber)

lemma boundary_poleFiber_card {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (S : Finset V)
    (pi : (v : {x : V // x ∈ S}) -> (SimpleGraph.incident H v.1) ≃ Fin 3)
    (vS : {x : V // x ∈ S}) :
    (SimpleGraph.edgeBoundary (petersenExpansion H S pi) (poleFiber vS)).card = 3 := by
  rw [boundary_poleFiber, poleAttachmentEdges_card]

/-- A nonempty shore of a cubic graph is cyclic if each of its vertices has
at most one neighbor outside the shore. -/
lemma cyclicShore_of_cubic_of_crossing_neighbors_le_one
    {W : Type*} [Fintype W] [DecidableEq W]
    (G : SimpleGraph W) [DecidableRel G.Adj] (hC : IsCubic G)
    (X : Finset W) (hX : X.Nonempty)
    (hcross : ∀ w, w ∈ X → (G.neighborFinset w \ X).card ≤ 1) :
    SimpleGraph.cyclicShore G X := by
  unfold SimpleGraph.cyclicShore
  let : Nonempty (X : Set W) := by
    obtain ⟨w, hw⟩ := hX
    exact ⟨⟨w, hw⟩⟩
  apply SimpleGraph.not_isAcyclic_of_two_le_degree
  intro w
  have hmap := G.map_neighborFinset_induce w
  have hcard := congrArg Finset.card hmap
  rw [Finset.card_map] at hcard
  let X' : Finset W :=
    @Set.toFinset W (X : Set W) (Subtype.fintype (Membership.mem (X : Set W)))
  have hdegree : (G.induce (X : Set W)).degree w =
      (G.neighborFinset w.1 ∩ X').card := by
    calc
      _ = @SimpleGraph.degree (X : Set W) (G.induce (X : Set W)) w
          (@Subtype.fintype (X : Set W) (Membership.mem ((G.induce (X : Set W)).neighborSet w)) (fun a => SimpleGraph.neighborSet.memDecidable (G.induce (X : Set W)) w a) (Subtype.fintype (Membership.mem (X : Set W)))) :=
        degree_fintype_irrel (G.induce (X : Set W)) w _ _
      _ = _ := by
        simpa only [SimpleGraph.card_neighborFinset_eq_degree] using hcard
  rw [hdegree]
  have hout := hcross w.1 w.2
  have hX'eq : X' = X := by ext; simp [X']
  rw [hX'eq]
  have htotal := Finset.card_inter_add_card_sdiff (G.neighborFinset w.1) X
  have hneighbor : (G.neighborFinset w.1).card = 3 := by
    rw [SimpleGraph.card_neighborFinset_eq_degree,
      ← incident_card_eq_degree G w.1, hC w.1]
  rw [hneighbor] at htotal
  omega

private lemma poleFiber_inside_crossing_neighbors_le_one
    {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (S : Finset V)
    (pi : (v : {x : V // x ∈ S}) → (SimpleGraph.incident H v.1) ≃ Fin 3)
    (vS : {x : V // x ∈ S}) (w : PetersenExpansionVertex S)
    (hw : w ∈ poleFiber vS) :
    ((petersenExpansion H S pi).neighborFinset w \ poleFiber vS).card ≤ 1 := by
  classical
  rw [Finset.card_le_one]
  intro y hy z hz
  obtain ⟨u, _hu, rfl⟩ := Finset.mem_image.mp hw
  have hyout : y ∉ poleFiber vS := (Finset.mem_sdiff.mp hy).2
  have hzout : z ∉ poleFiber vS := (Finset.mem_sdiff.mp hz).2
  have hyne (t : Fin 9) : y ≠ PetersenExpansionVertex.pole vS t := by
    intro h
    apply hyout
    exact Finset.mem_image.mpr ⟨t, Finset.mem_univ _, h.symm⟩
  have hzne (t : Fin 9) : z ≠ PetersenExpansionVertex.pole vS t := by
    intro h
    apply hzout
    exact Finset.mem_image.mpr ⟨t, Finset.mem_univ _, h.symm⟩
  have hadjy : (petersenExpansion H S pi).Adj (.pole vS u) y :=
    (SimpleGraph.mem_neighborFinset _ _ _).mp (Finset.mem_sdiff.mp hy).1
  have hadjz : (petersenExpansion H S pi).Adj (.pole vS u) z :=
    (SimpleGraph.mem_neighborFinset _ _ _).mp (Finset.mem_sdiff.mp hz).1
  obtain ⟨ry, hry, hay⟩ :=
    exists_attachAt_of_adj_pole H S pi vS u hadjy hyne
  obtain ⟨rz, hrz, haz⟩ :=
    exists_attachAt_of_adj_pole H S pi vS u hadjz hzne
  have hpi : pi vS (incidentOfPair H ry) = pi vS (incidentOfPair H rz) := by
    exact poleTerminal_injective (hry.trans hrz.symm)
  have hinc := (pi vS).injective hpi
  have hedge : s(vS.1, (ry : V)) = s(vS.1, (rz : V)) :=
    congrArg Subtype.val hinc
  rcases Sym2.eq_iff.mp hedge with h | h
  · have hr : ry = rz := Subtype.ext h.2
    subst rz
    exact hay.symm.trans haz
  · exact ((not_diag_of_anchor H ry.2) h.2).elim

private lemma poleFiber_outside_crossing_neighbors_le_one
    {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (S : Finset V)
    (pi : (v : {x : V // x ∈ S}) → (SimpleGraph.incident H v.1) ≃ Fin 3)
    (vS : {x : V // x ∈ S}) (w : PetersenExpansionVertex S)
    (hw : w ∈ Finset.univ \ poleFiber vS) :
    ((petersenExpansion H S pi).neighborFinset w \ (Finset.univ \ poleFiber vS)).card ≤ 1 := by
  classical
  rw [Finset.card_le_one]
  intro y hy z hz
  have hyin : y ∈ poleFiber vS := by
    simpa using (Finset.mem_sdiff.mp hy).2
  have hzin : z ∈ poleFiber vS := by
    simpa using (Finset.mem_sdiff.mp hz).2
  obtain ⟨uy, _huy, rfl⟩ := Finset.mem_image.mp hyin
  obtain ⟨uz, _huz, rfl⟩ := Finset.mem_image.mp hzin
  have hwne (t : Fin 9) : w ≠ PetersenExpansionVertex.pole vS t := by
    intro h
    exact (Finset.mem_sdiff.mp hw).2
      (Finset.mem_image.mpr ⟨t, Finset.mem_univ _, h.symm⟩)
  have hadjy : (petersenExpansion H S pi).Adj (.pole vS uy) w :=
    ((SimpleGraph.mem_neighborFinset _ _ _).mp (Finset.mem_sdiff.mp hy).1).symm
  have hadjz : (petersenExpansion H S pi).Adj (.pole vS uz) w :=
    ((SimpleGraph.mem_neighborFinset _ _ _).mp (Finset.mem_sdiff.mp hz).1).symm
  obtain ⟨ry, hry, hay⟩ :=
    exists_attachAt_of_adj_pole H S pi vS uy hadjy hwne
  obtain ⟨rz, hrz, haz⟩ :=
    exists_attachAt_of_adj_pole H S pi vS uz hadjz hwne
  have hrval : (ry : V) = (rz : V) :=
    attachAt_injective H S pi (hay.trans haz.symm)
  have hr : ry = rz := Subtype.ext hrval
  have hu : uy = uz := by
    rw [← hry, ← hrz, hr]
  exact congrArg (PetersenExpansionVertex.pole vS) hu

theorem petersenExpansion_cc3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (hConn : EdgeBoundaryAtLeast H 3) (S : Finset V)
    (pi : (v : {x : V // x ∈ S}) → (SimpleGraph.incident H v.1) ≃ Fin 3) :
    SimpleGraph.CyclicallyAtLeast (petersenExpansion H S pi) 3 := by
  intro X hX
  classical
  let Y := expansionProjectedShore S X
  by_cases hYempty : Y = ∅
  · exact boundary_three_of_projected_empty H S pi X hX.1 hYempty
  have hYnonempty : Y.Nonempty := Finset.nonempty_iff_ne_empty.mpr hYempty
  by_cases hYcompl : (Finset.univ \ Y).Nonempty
  · exact le_trans (hConn Y hYnonempty hYcompl)
      (projected_boundary_card_le_expansion_boundary H S pi X)
  · have hYcomplEmpty : Finset.univ \ Y = ∅ :=
      Finset.not_nonempty_iff_eq_empty.mp hYcompl
    have hprojectedCompl :
        expansionProjectedShore S (Finset.univ \ X) = ∅ := by
      rw [expansionProjectedShore_compl S X, hYcomplEmpty]
    have hboundCompl := boundary_three_of_projected_empty H S pi
      (Finset.univ \ X) hX.2.1 hprojectedCompl
    rwa [boundary_compl] at hboundCompl

lemma petersenExpansion_has_cyclic_three_cut
    {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (hC : IsCubic H)
    (S : Finset V)
    (pi : (v : {x : V // x ∈ S}) → (SimpleGraph.incident H v.1) ≃ Fin 3)
    (ha : 0 < S.card) :
    ∃ X : Finset (PetersenExpansionVertex S),
      SimpleGraph.IsCyclicCut (petersenExpansion H S pi) X ∧
        (SimpleGraph.edgeBoundary (petersenExpansion H S pi) X).card = 3 := by
  classical
  obtain ⟨v, hv⟩ := Finset.card_pos.mp ha
  let vS : {x : V // x ∈ S} := ⟨v, hv⟩
  let X := poleFiber vS
  have hGC := petersenExpansion_cubic H hC S pi
  have hX : X.Nonempty := by
    exact ⟨.pole vS 0, Finset.mem_image.mpr ⟨0, Finset.mem_univ _, rfl⟩⟩
  let e := (pi vS).symm 0
  obtain ⟨y, hy⟩ := Sym2.mem_iff_exists.mp (Finset.mem_filter.mp e.2).2
  have hey : s(vS.1, y) ∈ H.edgeFinset := by
    rw [← hy]
    exact (Finset.mem_filter.mp e.2).1
  let r : {x : V // s(vS.1, x) ∈ H.edgeFinset} := ⟨y, hey⟩
  let w := attachAt H S pi vS.1 r
  have hwout : w ∉ X := by
    intro hw
    obtain ⟨t, _ht, hwt⟩ := Finset.mem_image.mp hw
    apply attachAt_ne_pole H S pi r vS rfl t
    simpa [w] using hwt.symm
  have hXcompl : (Finset.univ \ X).Nonempty := by
    exact ⟨w, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hwout⟩⟩
  refine ⟨X, ⟨hX, hXcompl, ?_, ?_⟩, ?_⟩
  · exact cyclicShore_of_cubic_of_crossing_neighbors_le_one _ hGC X hX
      (poleFiber_inside_crossing_neighbors_le_one H S pi vS)
  · exact cyclicShore_of_cubic_of_crossing_neighbors_le_one _ hGC
      (Finset.univ \ X) hXcompl
      (poleFiber_outside_crossing_neighbors_le_one H S pi vS)
  · exact boundary_poleFiber_card H S pi vS

theorem petersenExpansion_cc3_exact {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (hC : IsCubic H)
    (hConn : EdgeBoundaryAtLeast H 3) (S : Finset V)
    (pi : (v : {x : V // x ∈ S}) → (SimpleGraph.incident H v.1) ≃ Fin 3) (ha : 0 < S.card) :
    CyclicallyExactlyThree (petersenExpansion H S pi) :=
  ⟨petersenExpansion_cc3 H hConn S pi,
    petersenExpansion_has_cyclic_three_cut H hC S pi ha⟩


end SnarkBounds
