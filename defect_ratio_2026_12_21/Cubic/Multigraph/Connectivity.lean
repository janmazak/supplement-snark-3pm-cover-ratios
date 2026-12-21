module

public import Mathlib.Combinatorics.Graph.Delete
public import Mathlib.Combinatorics.Graph.Simple
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Data.Set.Card
public import Mathlib.Algebra.BigOperators.Finprod
public import Mathlib.Combinatorics.Graph.Maps

@[expose] public section

/-! Connectivity ignores loops and parallel multiplicity; cuts retain each edge identity.
The ambient types need not be finite. -/

namespace Graph

variable {α β : Type*} (G : Graph α β)

/-- Reachability between actual vertices, through the underlying simple graph. -/
def Reachable (u v : V(G)) : Prop := G.toSimpleGraph.Reachable u v

/-- A connected multigraph has at least one vertex. -/
def Connected : Prop := G.toSimpleGraph.Connected

/-- Preconnectedness permits the empty graph. -/
def Preconnected : Prop := G.toSimpleGraph.Preconnected

@[simp] theorem connected_iff_toSimpleGraph : G.Connected ↔ G.toSimpleGraph.Connected := Iff.rfl

@[simp] theorem preconnected_iff_toSimpleGraph :
    G.Preconnected ↔ G.toSimpleGraph.Preconnected := Iff.rfl

/-- The cut of a shore. Each parallel edge is a distinct member; loops never cross. -/
def edgeBoundary (S : Set α) : Set β :=
  {e | ∃ x ∈ S, ∃ y ∉ S, G.IsLink e x y}

variable {G}

theorem edgeBoundary_subset (S : Set α) : G.edgeBoundary S ⊆ E(G) := by
  rintro e ⟨x, _, y, _, h⟩
  exact h.edge_mem

theorem edgeBoundary_compl (S : Set α) : G.edgeBoundary Sᶜ = G.edgeBoundary S := by
  ext e
  constructor <;> rintro ⟨x, hx, y, hy, h⟩
  · exact ⟨y, by simpa using hy, x, hx, h.symm⟩
  · exact ⟨y, hy, x, by simpa using hx, h.symm⟩

theorem not_isLoopAt_of_mem_edgeBoundary {S : Set α} {e : β}
    (he : e ∈ G.edgeBoundary S) (z : α) : ¬ G.IsLoopAt e z := by
  rintro hz
  obtain ⟨x, hx, y, hy, h⟩ := he
  have hzx := hz.eq_of_inc h.inc_left
  have hzy := hz.eq_of_inc h.inc_right
  exact hy ((hzx.symm.trans hzy) ▸ hx)

instance edgeBoundary_finite [Finite E(G)] (S : Set α) : Finite (G.edgeBoundary S) :=
  Finite.of_injective (fun e => (⟨e.1, edgeBoundary_subset S e.2⟩ : E(G)))
    (fun _ _ h => Subtype.ext (congrArg (fun e : E(G) => e.1) h))

/-- Membership in the vertex set of a vertex deletion. -/
theorem mem_vertexSet_deleteVerts_iff (S : Set α) (x : α) :
    x ∈ V(G.deleteVerts S) ↔ x ∈ V(G) ∧ x ∉ S := by
  rw [vertexSet_deleteVerts, Set.mem_sdiff]

/-- Adjacency in a vertex deletion. -/
theorem deleteVerts_adj (S : Set α) (u v : α) :
    (G.deleteVerts S).Adj u v ↔ G.Adj u v ∧ u ∉ S ∧ v ∉ S := by
  constructor
  · rintro ⟨e, he⟩
    obtain ⟨h, hu, hv⟩ := (deleteVerts_isLink G S).mp he
    exact ⟨⟨e, h⟩, hu, hv⟩
  · rintro ⟨⟨e, he⟩, hu, hv⟩
    exact ⟨e, (deleteVerts_isLink G S).mpr ⟨he, hu, hv⟩⟩

variable (G)

/-- Cut formulation of edge connectivity. Bounds count actual edge identities, including parallel
edges. For an infinite edge set `ncard` returns `0` on infinite cuts, so the bound is meaningful
only for finite graphs; no finiteness argument is needed to state it. -/
def EdgeConnAtLeast (k : ℕ) : Prop :=
  ∀ S : Set α, S ⊆ V(G) → S.Nonempty → (V(G) \ S).Nonempty →
    k ≤ (G.edgeBoundary S).ncard

@[simp] theorem edgeConnAtLeast_zero : G.EdgeConnAtLeast 0 := by
  intro S _ _ _
  exact Nat.zero_le _

theorem EdgeConnAtLeast.mono {k l : ℕ}
    (h : G.EdgeConnAtLeast k) (hl : l ≤ k) :
    G.EdgeConnAtLeast l := by
  intro S hs hS hSc
  exact hl.trans (h S hs hS hSc)

variable {G}

/-- A walk cannot leave a shore unless it uses a cut edge. This lemma uses
Mathlib's walk infrastructure without losing the original cut identities. -/
theorem reachable_mem_of_boundary_deleted {S : Set α} {u v : V(G)}
    (hu : (u : α) ∈ S)
    (h : (G.deleteEdges (G.edgeBoundary S)).toSimpleGraph.Reachable
      ⟨u, u.2⟩ ⟨v, v.2⟩) : (v : α) ∈ S := by
  obtain ⟨p⟩ := h
  have step : ∀ a b : V(G.deleteEdges (G.edgeBoundary S)),
      (G.deleteEdges (G.edgeBoundary S)).toSimpleGraph.Adj a b →
      (a : α) ∈ S → (b : α) ∈ S := by
    intro a b hab ha
    obtain ⟨_, e, he⟩ := hab
    have he' : G.IsLink e a b ∧ e ∉ G.edgeBoundary S := he
    by_contra hb
    exact he'.2 ⟨a, ha, b, hb, he'.1⟩
  have preserve : ∀ {a b : V(G.deleteEdges (G.edgeBoundary S))},
      (G.deleteEdges (G.edgeBoundary S)).toSimpleGraph.Walk a b →
      (a : α) ∈ S → (b : α) ∈ S := by
    intro a b q
    induction q with
    | nil => exact id
    | @cons a b c hab q ih => exact fun ha => ih (step a b hab ha)
  exact preserve p hu

/-- A nonempty proper shore disconnects its two sides when its cut is removed. -/
theorem not_reachable_of_boundary_deleted {S : Set α} {u v : V(G)}
    (hu : (u : α) ∈ S) (hv : (v : α) ∉ S) :
    ¬ (G.deleteEdges (G.edgeBoundary S)).toSimpleGraph.Reachable
      ⟨u, u.2⟩ ⟨v, v.2⟩ :=
  fun h => hv (reachable_mem_of_boundary_deleted hu h)

/-- For finite graphs, cut bounds are equivalent to retaining preconnectedness after removing
fewer than `k` actual edges. -/
theorem edgeConnAtLeast_iff_deleteEdges_preconnected [Finite E(G)] (k : ℕ) :
    G.EdgeConnAtLeast k ↔
      ∀ F : Set β, F ⊆ E(G) → F.ncard < k → (G.deleteEdges F).Preconnected := by
  classical
  constructor
  · intro h F hF hsmall u v
    by_contra hnot
    let S : Set α := {x | ∃ hx : x ∈ V(G.deleteEdges F),
      (G.deleteEdges F).toSimpleGraph.Reachable u ⟨x, hx⟩}
    have hSsub : S ⊆ V(G) := fun _ hx => hx.choose
    have hu : (u : α) ∈ S := ⟨u.2, .rfl⟩
    have hv : (v : α) ∉ S := by
      rintro ⟨hx, hr⟩
      exact hnot hr
    have hboundary : G.edgeBoundary S ⊆ F := by
      rintro e ⟨x, hx, y, hy, he⟩
      by_contra heF
      obtain ⟨hxV, hxreach⟩ := hx
      have hxy : (G.deleteEdges F).toSimpleGraph.Adj
          ⟨x, hxV⟩ ⟨y, he.right_mem⟩ := by
        refine ⟨?_, e, he, heF⟩
        intro hxy
        have heq : x = y := congrArg Subtype.val hxy
        exact hy (heq ▸ (show x ∈ S from ⟨hxV, hxreach⟩))
      exact hy ⟨he.right_mem, hxreach.trans hxy.reachable⟩
    have hcard : (G.edgeBoundary S).ncard ≤ F.ncard :=
      Set.ncard_le_ncard hboundary ((Set.toFinite E(G)).subset hF)
    exact (Nat.not_lt_of_ge (h S hSsub ⟨u, hu⟩ ⟨v, v.2, hv⟩))
      (hcard.trans_lt hsmall)
  · intro h S hSsub hS hSc
    by_contra! hsmall
    obtain ⟨u, hu⟩ := hS
    obtain ⟨v, hvV, hv⟩ := hSc
    have hconn := h (G.edgeBoundary S) (edgeBoundary_subset S) hsmall
    exact not_reachable_of_boundary_deleted (G := G)
      (u := ⟨u, hSsub hu⟩) (v := ⟨v, hvV⟩) hu hv
      (hconn ⟨u, hSsub hu⟩ ⟨v, hvV⟩)

end Graph

namespace Graph

theorem root_conservation_of_edgewise_contributions {α β M : Type*} [DecidableEq α] [DecidableEq β] [AddCommGroup M] (u : α) (E E1 E2 : Set β) [DecidablePred (fun e : β => e ∈ E)] [DecidablePred (fun e : β => e ∈ E1)] [DecidablePred (fun e : β => e ∈ E2)] (hE : E.Finite) (hd tl : β → α) (f1 f2 : α → α) (g g1 g2 : β → M) (hcontribution : ∀ e ∈ E, (if hd e = u then g e else 0) - (if tl e = u then g e else 0) = ((if e ∉ E1 ∧ f1 (hd e) = u then g1 e else 0) - (if e ∉ E1 ∧ f1 (tl e) = u then g1 e else 0)) + ((if e ∉ E2 ∧ f2 (hd e) = u then g2 e else 0) - (if e ∉ E2 ∧ f2 (tl e) = u then g2 e else 0))) (hroot1 : (∑ᶠ (e : β) (_ : e ∈ E ∧ e ∉ E1 ∧ f1 (hd e) = u), g1 e) = ∑ᶠ (e : β) (_ : e ∈ E ∧ e ∉ E1 ∧ f1 (tl e) = u), g1 e) (hroot2 : (∑ᶠ (e : β) (_ : e ∈ E ∧ e ∉ E2 ∧ f2 (hd e) = u), g2 e) = ∑ᶠ (e : β) (_ : e ∈ E ∧ e ∉ E2 ∧ f2 (tl e) = u), g2 e) : (∑ᶠ (e : β) (_ : e ∈ E ∧ hd e = u), g e) = ∑ᶠ (e : β) (_ : e ∈ E ∧ tl e = u), g e := by
  classical
  -- A restricted finsum over `E` and a predicate is the filtered sum over `hE.toFinset`.
  have hsupp (P : β → Prop) [DecidablePred P] (φ : β → M) :
      (∑ᶠ (e : β) (_ : e ∈ E ∧ P e), φ e) = ∑ e ∈ hE.toFinset with P e, φ e := by
    let S : Set β := {e | e ∈ E ∧ P e}
    have hS : S.Finite := hE.subset (fun _ he => he.1)
    change (∑ᶠ (e : β) (_ : e ∈ S), φ e) = _
    rw [finsum_mem_eq_finite_toFinset_sum φ hS]
    have hfilter : hS.toFinset = hE.toFinset.filter P := by
      ext e
      rw [Set.Finite.mem_toFinset, Finset.mem_filter, Set.Finite.mem_toFinset]
      exact Iff.rfl
    rw [hfilter]
  -- The two goal sums as signed sums of `g` over the edge finset.
  have hgoalHead : (∑ᶠ (e : β) (_ : e ∈ E ∧ hd e = u), g e) =
      ∑ e ∈ hE.toFinset, (if hd e = u then g e else 0) := by
    rw [hsupp (fun e => hd e = u) g, Finset.sum_filter]
  have hgoalTail : (∑ᶠ (e : β) (_ : e ∈ E ∧ tl e = u), g e) =
      ∑ e ∈ hE.toFinset, (if tl e = u then g e else 0) := by
    rw [hsupp (fun e => tl e = u) g, Finset.sum_filter]
  -- Each quotient signed sum is the restricted finsum of the root balances.
  have hA1 : (∑ e ∈ hE.toFinset, (if e ∉ E1 ∧ f1 (hd e) = u then g1 e else 0)) =
      ∑ᶠ (e : β) (_ : e ∈ E ∧ e ∉ E1 ∧ f1 (hd e) = u), g1 e := by
    rw [← Finset.sum_filter, ← hsupp (fun e => e ∉ E1 ∧ f1 (hd e) = u) g1]
  have hB1 : (∑ e ∈ hE.toFinset, (if e ∉ E1 ∧ f1 (tl e) = u then g1 e else 0)) =
      ∑ᶠ (e : β) (_ : e ∈ E ∧ e ∉ E1 ∧ f1 (tl e) = u), g1 e := by
    rw [← Finset.sum_filter, ← hsupp (fun e => e ∉ E1 ∧ f1 (tl e) = u) g1]
  have hA2 : (∑ e ∈ hE.toFinset, (if e ∉ E2 ∧ f2 (hd e) = u then g2 e else 0)) =
      ∑ᶠ (e : β) (_ : e ∈ E ∧ e ∉ E2 ∧ f2 (hd e) = u), g2 e := by
    rw [← Finset.sum_filter, ← hsupp (fun e => e ∉ E2 ∧ f2 (hd e) = u) g2]
  have hB2 : (∑ e ∈ hE.toFinset, (if e ∉ E2 ∧ f2 (tl e) = u then g2 e else 0)) =
      ∑ᶠ (e : β) (_ : e ∈ E ∧ e ∉ E2 ∧ f2 (tl e) = u), g2 e := by
    rw [← Finset.sum_filter, ← hsupp (fun e => e ∉ E2 ∧ f2 (tl e) = u) g2]
  -- Sum the per-edge identity over the edge finset.
  have hsum :
      (∑ e ∈ hE.toFinset, ((if hd e = u then g e else 0) - (if tl e = u then g e else 0))) =
        ∑ e ∈ hE.toFinset,
          (((if e ∉ E1 ∧ f1 (hd e) = u then g1 e else 0) -
              (if e ∉ E1 ∧ f1 (tl e) = u then g1 e else 0)) +
            ((if e ∉ E2 ∧ f2 (hd e) = u then g2 e else 0) -
              (if e ∉ E2 ∧ f2 (tl e) = u then g2 e else 0))) :=
    Finset.sum_congr rfl fun e he => hcontribution e (hE.mem_toFinset.mp he)
  -- The summed quotient contributions vanish by the two root balances.
  have hzero :
      (∑ e ∈ hE.toFinset,
          (((if e ∉ E1 ∧ f1 (hd e) = u then g1 e else 0) -
              (if e ∉ E1 ∧ f1 (tl e) = u then g1 e else 0)) +
            ((if e ∉ E2 ∧ f2 (hd e) = u then g2 e else 0) -
              (if e ∉ E2 ∧ f2 (tl e) = u then g2 e else 0)))) = 0 := by
    rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_sub_distrib, hA1, hB1,
      hA2, hB2, hroot1, hroot2]
    simp only [sub_self, add_zero]
  -- Hence the signed head and tail sums agree.
  have hdiff :
      (∑ e ∈ hE.toFinset, (if hd e = u then g e else 0)) -
        (∑ e ∈ hE.toFinset, (if tl e = u then g e else 0)) = 0 := by
    rw [← Finset.sum_sub_distrib, hsum, hzero]
  have hval : (∑ e ∈ hE.toFinset, (if hd e = u then g e else 0)) =
      ∑ e ∈ hE.toFinset, (if tl e = u then g e else 0) :=
    sub_eq_zero.mp hdiff
  rw [hgoalHead, hgoalTail]
  exact hval

end Graph

namespace Graph

/-- BA012A01 helper: the seam sign. -/
theorem seymour_glue_seam_sign (a b : ZMod 2 × ZMod 3) (ha : a ≠ 0) (hb : b ≠ 0)
    (ha2 : a.1 = 0) (hb2 : b.1 = 0) : b = a ∨ b = -a := by
  rcases a with ⟨a2, a3⟩
  rcases b with ⟨b2, b3⟩
  change a2 = 0 at ha2
  change b2 = 0 at hb2
  have ha3 : a3 ≠ 0 := by
    intro hz
    apply ha
    exact Prod.ext ha2 hz
  have hb3 : b3 ≠ 0 := by
    intro hz
    apply hb
    exact Prod.ext hb2 hz
  have haV : (a3 : Fin 3).val ≠ 0 := by
    intro hz
    exact ha3 (Fin.ext hz)
  have hbV : (b3 : Fin 3).val ≠ 0 := by
    intro hz
    exact hb3 (Fin.ext hz)
  have haCases : (a3 : Fin 3).val = 1 ∨ (a3 : Fin 3).val = 2 := by
    have hr : (a3 : Fin 3).val < 3 := a3.isLt
    omega
  have hbCases : (b3 : Fin 3).val = 1 ∨ (b3 : Fin 3).val = 2 := by
    have hr : (b3 : Fin 3).val < 3 := b3.isLt
    omega
  rcases haCases with ha1 | ha2v <;> rcases hbCases with hb1 | hb2v
  · have hA : a3 = 1 := Fin.ext ha1
    have hB : b3 = 1 := Fin.ext hb1
    subst a3
    subst b3
    left
    exact Prod.ext (hb2.trans ha2.symm) rfl
  · have hA : a3 = 1 := Fin.ext ha1
    have hB : b3 = 2 := Fin.ext hb2v
    subst a3
    subst b3
    right
    apply Prod.ext
    · rw [hb2, ha2]
      exact neg_zero.symm
    · change (2 : ZMod 3) = -(1 : ZMod 3)
      decide
  · have hA : a3 = 2 := Fin.ext ha2v
    have hB : b3 = 1 := Fin.ext hb1
    subst a3
    subst b3
    right
    apply Prod.ext
    · rw [hb2, ha2]
      exact neg_zero.symm
    · change (1 : ZMod 3) = -(2 : ZMod 3)
      decide
  · have hA : a3 = 2 := Fin.ext ha2v
    have hB : b3 = 2 := Fin.ext hb2v
    subst a3
    subst b3
    left
    exact Prod.ext (hb2.trans ha2.symm) rfl

/-- BA012A01 helper: the two orientations of a crossing edge. -/
theorem seymour_glue_crossing_orientation_cases
    {α β : Type*} (G : Graph α β) (e : β) (a b : α) (hd tl : β → α)
    (hlink : G.IsLink e a b) (horient : G.IsLink e (tl e) (hd e))
    (hne : a ≠ b) :
    (hd e = a ∧ tl e = b) ∨ (hd e = b ∧ tl e = a) := by
  have hhd : hd e = a ∨ hd e = b := G.eq_or_eq_of_isLink_of_isLink horient.symm hlink
  have htl : tl e = a ∨ tl e = b := G.eq_or_eq_of_isLink_of_isLink horient hlink
  rcases hhd with hh | hh <;> rcases htl with ht | ht
  · have hloop : G.IsLink e a a := by rw [hh, ht] at horient; exact horient
    rcases G.eq_or_eq_of_isLink_of_isLink hlink.symm hloop with h | h
    · exact (hne h.symm).elim
    · exact (hne h.symm).elim
  · exact Or.inl ⟨hh, ht⟩
  · exact Or.inr ⟨hh, ht⟩
  · have hloop : G.IsLink e b b := by rw [hh, ht] at horient; exact horient
    rcases G.eq_or_eq_of_isLink_of_isLink hlink hloop with h | h
    · exact (hne h).elim
    · exact (hne h).elim

/-- BA012A01 helper: one-side conservation after a two-contraction split. -/
theorem seymour_glue_conservation_on_split_side
    {α β M : Type*} [AddCommGroup M]
    (G : Graph α β) (u : α) (S T : Set α) (ES ET : Set β) (e0 : β)
    (f : α → α) [DecidablePred (fun e : β => e ∈ ES)]
    (hsplitV : S ∪ T ∪ {u} = V(G)) (hdisjST : Disjoint S T)
    (huS : u ∉ S)
    (hEsplit : E(G) = ES ∪ ET ∪ {e0}) (he0 : e0 ∉ ES ∪ ET)
    (hETends : ∀ e ∈ ET, ∀ a b : α, G.IsLink e a b →
      (a ∈ T ∨ a = u) ∧ (b ∈ T ∨ b = u))
    (hcollapse : ∀ y, (y ∈ T ∨ y = u) → f y = u)
    (hfix : ∀ y, y ∉ T → y ≠ u → f y = y)
    (hd tl : β → α) (horient : ∀ e ∈ E(G), G.IsLink e (tl e) (hd e))
    (g gKeep gOther : β → M)
    (hg : ∀ e ∈ E(G), g e = if e ∈ ES then gKeep e else gOther e)
    (hseam : gOther e0 = gKeep e0)
    (hqc : ∀ x ∈ f '' V(G),
      (∑ᶠ (e : β) (_ : e ∈ E(G) ∧ e ∉ ET ∧ f (hd e) = x), gKeep e) =
        ∑ᶠ (e : β) (_ : e ∈ E(G) ∧ e ∉ ET ∧ f (tl e) = x), gKeep e) :
    ∀ v ∈ S,
      (∑ᶠ (e : β) (_ : e ∈ E(G) ∧ hd e = v), g e) =
        ∑ᶠ (e : β) (_ : e ∈ E(G) ∧ tl e = v), g e := by
  classical
  intro v hv
  have hvT : v ∉ T := fun hv' => (Set.disjoint_left.mp hdisjST hv) hv'
  have hvu : v ≠ u := fun h => huS (h ▸ hv)
  have hfv : f v = v := hfix v hvT hvu
  have hfvG : v ∈ V(G) := by
    rw [← hsplitV]
    exact Or.inl (Or.inl hv)
  have himage : v ∈ f '' V(G) := ⟨v, hfvG, hfv⟩
  have hfiber (y : α) : f y = v ↔ y = v := by
    constructor
    · intro hfy
      by_cases hy : y ∈ T ∨ y = u
      · have hcollapseY := hcollapse y hy
        rw [hcollapseY] at hfy
        exact (hvu hfy.symm).elim
      · have hfixY := hfix y (fun hyT => hy (Or.inl hyT))
          (fun hyu => hy (Or.inr hyu))
        rw [hfixY] at hfy
        exact hfy
    · intro hy
      rw [hy, hfv]
  have hhdset : {e : β | e ∈ E(G) ∧ hd e = v} =
      {e : β | e ∈ E(G) ∧ e ∉ ET ∧ f (hd e) = v} := by
    ext e
    constructor
    · rintro ⟨he, hhdv⟩
      refine ⟨he, ?_, ?_⟩
      · intro heT
        obtain ⟨_, hhdloc⟩ := hETends e heT (tl e) (hd e) (horient e he)
        rcases hhdloc with hV | hu
        · exact (Set.disjoint_left.mp hdisjST hv (hhdv ▸ hV)).elim
        · exact hvu (hhdv.symm.trans hu)
      · rw [hhdv, hfv]
    · rintro ⟨he, _, hfiberHd⟩
      exact ⟨he, (hfiber (hd e)).mp hfiberHd⟩
  have htlset : {e : β | e ∈ E(G) ∧ tl e = v} =
      {e : β | e ∈ E(G) ∧ e ∉ ET ∧ f (tl e) = v} := by
    ext e
    constructor
    · rintro ⟨he, htlv⟩
      refine ⟨he, ?_, ?_⟩
      · intro heT
        obtain ⟨htlloc, _⟩ := hETends e heT (tl e) (hd e) (horient e he)
        rcases htlloc with hV | hu
        · exact (Set.disjoint_left.mp hdisjST hv (htlv ▸ hV)).elim
        · exact hvu (htlv.symm.trans hu)
      · rw [htlv, hfv]
    · rintro ⟨he, _, hfiberTl⟩
      exact ⟨he, (hfiber (tl e)).mp hfiberTl⟩
  have hvalue : ∀ e, e ∈ E(G) → e ∉ ET → g e = gKeep e := by
    intro e he heT
    have hparts : e ∈ ES ∨ e = e0 := by
      rw [hEsplit] at he
      rcases he with (hES | hET) | he0
      · exact Or.inl hES
      · exact (heT hET).elim
      · exact Or.inr he0
    rcases hparts with hES | he0eq
    · rw [hg e he, ite_eq_left hES]
    · subst e
      have he0ES : e0 ∉ ES := fun h => he0 (Or.inl h)
      rw [hg e0 he, ite_eq_right he0ES, hseam]
  calc
    (∑ᶠ (e : β) (_ : e ∈ E(G) ∧ hd e = v), g e) =
        ∑ᶠ (e : β) (_ : e ∈ E(G) ∧ e ∉ ET ∧ f (hd e) = v), gKeep e :=
      finsum_mem_congr hhdset (fun e he => hvalue e he.1 he.2.1)
    _ = ∑ᶠ (e : β) (_ : e ∈ E(G) ∧ e ∉ ET ∧ f (tl e) = v), gKeep e :=
      hqc v himage
    _ = ∑ᶠ (e : β) (_ : e ∈ E(G) ∧ tl e = v), g e :=
      (finsum_mem_congr htlset (fun e he => hvalue e he.1 he.2.1)).symm

/-- BA012A01 helper: the piecewise flow is nowhere zero, has zero root coordinate, and its seam
value is the kept one. -/
theorem seymour_glue_piecewise_flow_data
    {α β : Type*} (G : Graph α β) (u : α) (E ES ET : Set β) (e0 : β)
    [DecidablePred (fun e : β => e ∈ ES)]
    (hdisj : Disjoint ES ET)
    (he0 : e0 ∉ ES ∪ ET)
    (fKeep fOther : α → α)
    (gKeep gOther : β → ZMod 2 × ZMod 3)
    (hnzKeep : ∀ e ∈ E, e ∉ ET → gKeep e ≠ 0)
    (hnzOther : ∀ e ∈ E, e ∉ ES → gOther e ≠ 0)
    (hrootKeep : ∀ e ∈ E, e ∉ ET → ∀ a b : α, G.IsLink e a b →
      fKeep a = u → (gKeep e).1 = 0)
    (hrootOther : ∀ e ∈ E, e ∉ ES → ∀ a b : α, G.IsLink e a b →
      fOther a = u → (gOther e).1 = 0)
    (hfKeep : fKeep u = u) (hfOther : fOther u = u)
    (hseam : gOther e0 = gKeep e0) :
    (∀ e ∈ E, (if e ∈ ES then gKeep e else gOther e) ≠ 0) ∧
      (∀ e ∈ E, ∀ x, G.IsLink e u x →
        ((if e ∈ ES then gKeep e else gOther e)).1 = 0) ∧
      (if e0 ∈ ES then gKeep e0 else gOther e0) = gKeep e0 := by
  refine ⟨?_, ?_, ?_⟩
  · intro e he
    by_cases hES : e ∈ ES
    · have hET : e ∉ ET := fun h => (Set.disjoint_left.mp hdisj hES) h
      simpa only [ite_eq_left hES] using hnzKeep e he hET
    · simpa only [ite_eq_right hES] using hnzOther e he hES
  · intro e he x hlink
    by_cases hES : e ∈ ES
    · have hET : e ∉ ET := fun h => (Set.disjoint_left.mp hdisj hES) h
      simpa only [ite_eq_left hES] using hrootKeep e he hET u x hlink hfKeep
    · simpa only [ite_eq_right hES] using hrootOther e he hES u x hlink hfOther
  · have he0ES : e0 ∉ ES := fun h => he0 (Or.inl h)
    simpa only [ite_eq_right he0ES] using hseam

/-- BA012A01 helper: the edgewise signed root contribution of the glued flow. -/
theorem seymour_glue_root_delta_edgewise
    {α β : Type*} [DecidableEq α] [DecidableEq β]
    (G : Graph α β) (u : α) (V1 V2 : Set α) (E1 E2 : Set β) (e0 : β)
    [DecidablePred (fun e : β => e ∈ E1)] [DecidablePred (fun e : β => e ∈ E2)]
    (hdisjV : Disjoint V1 V2) (hu1 : u ∉ V1) (hu2 : u ∉ V2)
    (hEsplit : E(G) = E1 ∪ E2 ∪ {e0}) (hE12 : Disjoint E1 E2)
    (he0 : e0 ∉ E1 ∪ E2)
    (he0cross : ∃ a b : α, G.IsLink e0 a b ∧ a ∈ V1 ∧ b ∈ V2)
    (hE1 : ∀ e ∈ E1, ∀ a b : α, G.IsLink e a b →
      (a ∈ V1 ∨ a = u) ∧ (b ∈ V1 ∨ b = u))
    (hE2 : ∀ e ∈ E2, ∀ a b : α, G.IsLink e a b →
      (a ∈ V2 ∨ a = u) ∧ (b ∈ V2 ∨ b = u))
    (f1 f2 : α → α)
    (hf1 : ∀ y, (y ∈ V1 ∨ y = u) → f1 y = u)
    (hf1' : ∀ y, y ∉ V1 → y ≠ u → f1 y = y)
    (hf2 : ∀ y, (y ∈ V2 ∨ y = u) → f2 y = u)
    (hf2' : ∀ y, y ∉ V2 → y ≠ u → f2 y = y)
    (hd tl : β → α) (horient : ∀ e ∈ E(G), G.IsLink e (tl e) (hd e))
    (g1n g2 : β → ZMod 2 × ZMod 3) (hseam : g1n e0 = g2 e0) :
    ∀ e ∈ E(G),
      ((if hd e = u then (if e ∈ E1 then g2 e else g1n e) else 0) -
        (if tl e = u then (if e ∈ E1 then g2 e else g1n e) else 0)) =
      ((if e ∉ E1 ∧ f1 (hd e) = u then g1n e else 0) -
          (if e ∉ E1 ∧ f1 (tl e) = u then g1n e else 0)) +
      ((if e ∉ E2 ∧ f2 (hd e) = u then g2 e else 0) -
          (if e ∉ E2 ∧ f2 (tl e) = u then g2 e else 0)) := by
  have he0E : e0 ∈ E(G) := by
    rw [hEsplit]
    simp only [Set.mem_union, Set.mem_singleton_iff]
    exact Or.inr trivial
  obtain ⟨a, b, hab, ha, hb⟩ := he0cross
  have hne : a ≠ b := fun h => (Set.disjoint_left.mp hdisjV ha) (h ▸ hb)
  intro e he
  have hparts : e ∈ E1 ∨ e ∈ E2 ∨ e = e0 := by
    rw [hEsplit] at he
    rcases he with (h1 | h2) | h0
    · exact Or.inl h1
    · exact Or.inr (Or.inl h2)
    · exact Or.inr (Or.inr h0)
  rcases hparts with h1 | h2 | h0
  · have h2not : e ∉ E2 := fun h => (Set.disjoint_left.mp hE12 h1) h
    have hloc : (hd e ∈ V1 ∨ hd e = u) ∧ (tl e ∈ V1 ∨ tl e = u) := by
      have h := hE1 e h1 (tl e) (hd e) (horient e he)
      exact ⟨h.2, h.1⟩
    have hmap : ∀ y, (y ∈ V1 ∨ y = u) → (f2 y = u ↔ y = u) := by
      intro y hy
      rcases hy with hy | hyu
      · have hy2 : y ∉ V2 := fun hy' => (Set.disjoint_left.mp hdisjV hy) hy'
        have hyu' : y ≠ u := fun h => hu1 (h ▸ hy)
        rw [hf2' y hy2 hyu']
      · subst y
        exact ⟨fun _ => rfl, fun _ => hf2 u (Or.inr rfl)⟩
    have hlhs : ((if hd e = u then (if e ∈ E1 then g2 e else g1n e) else 0) -
        (if tl e = u then (if e ∈ E1 then g2 e else g1n e) else 0)) =
        ((if hd e = u then g2 e else 0) - (if tl e = u then g2 e else 0)) := by
      rw [ite_eq_left h1]
    have hr1 : ((if e ∉ E1 ∧ f1 (hd e) = u then g1n e else 0) -
        (if e ∉ E1 ∧ f1 (tl e) = u then g1n e else 0)) = 0 := by
      simp only [h1, not_true, false_and, ite_false, sub_self]
    have hr2 : ((if e ∉ E2 ∧ f2 (hd e) = u then g2 e else 0) -
        (if e ∉ E2 ∧ f2 (tl e) = u then g2 e else 0)) =
        ((if hd e = u then g2 e else 0) - (if tl e = u then g2 e else 0)) := by
      have hhd := hmap (hd e) hloc.1
      have htl := hmap (tl e) hloc.2
      simp only [h2not, not_false_eq_true, true_and]
      simp only [hhd, htl]
    rw [hlhs, hr1, hr2, zero_add]
  · have h1not : e ∉ E1 := fun h => (Set.disjoint_left.mp hE12 h) h2
    have hloc : (hd e ∈ V2 ∨ hd e = u) ∧ (tl e ∈ V2 ∨ tl e = u) := by
      have h := hE2 e h2 (tl e) (hd e) (horient e he)
      exact ⟨h.2, h.1⟩
    have hmap : ∀ y, (y ∈ V2 ∨ y = u) → (f1 y = u ↔ y = u) := by
      intro y hy
      rcases hy with hy | hyu
      · have hy1 : y ∉ V1 := fun hy' => (Set.disjoint_left.mp hdisjV hy') hy
        have hyu' : y ≠ u := fun h => hu2 (h ▸ hy)
        rw [hf1' y hy1 hyu']
      · subst y
        exact ⟨fun _ => rfl, fun _ => hf1 u (Or.inr rfl)⟩
    have hlhs : ((if hd e = u then (if e ∈ E1 then g2 e else g1n e) else 0) -
        (if tl e = u then (if e ∈ E1 then g2 e else g1n e) else 0)) =
        ((if hd e = u then g1n e else 0) - (if tl e = u then g1n e else 0)) := by
      rw [ite_eq_right h1not]
    have hr1 : ((if e ∉ E1 ∧ f1 (hd e) = u then g1n e else 0) -
        (if e ∉ E1 ∧ f1 (tl e) = u then g1n e else 0)) =
        ((if hd e = u then g1n e else 0) - (if tl e = u then g1n e else 0)) := by
      have hhd := hmap (hd e) hloc.1
      have htl := hmap (tl e) hloc.2
      simp only [h1not, not_false_eq_true, true_and]
      simp only [hhd, htl]
    have hr2 : ((if e ∉ E2 ∧ f2 (hd e) = u then g2 e else 0) -
        (if e ∉ E2 ∧ f2 (tl e) = u then g2 e else 0)) = 0 := by
      simp only [h2, not_true, false_and, ite_false, sub_self]
    rw [hlhs, hr1, hr2, add_zero]
  · subst e
    have h1not : e0 ∉ E1 := fun h => he0 (Or.inl h)
    have h2not : e0 ∉ E2 := fun h => he0 (Or.inr h)
    have hau : a ≠ u := fun h => hu1 (h ▸ ha)
    have hbu : b ≠ u := fun h => hu2 (h ▸ hb)
    have hf1a : f1 a = u := hf1 a (Or.inl ha)
    have hf1b : f1 b = b :=
      hf1' b (fun hb1 => (Set.disjoint_left.mp hdisjV hb1) hb) hbu
    have hf2a : f2 a = a :=
      hf2' a (fun ha2 => (Set.disjoint_left.mp hdisjV ha) ha2) hau
    have hf2b : f2 b = u := hf2 b (Or.inl hb)
    have hb1u : f1 b ≠ u := fun h => hbu (hf1b.symm.trans h)
    have ha2u : f2 a ≠ u := fun h => hau (hf2a.symm.trans h)
    have hends := seymour_glue_crossing_orientation_cases G e0 a b hd tl hab
      (horient e0 he0E) hne
    rcases hends with ⟨hhd, htl⟩ | ⟨hhd, htl⟩
    · rw [hhd, htl, ite_eq_right h1not]
      have hL : (if a = u then g1n e0 else 0) - (if b = u then g1n e0 else 0) = 0 := by
        rw [ite_eq_right hau, ite_eq_right hbu, sub_self]
      have hR1 : (if e0 ∉ E1 ∧ f1 a = u then g1n e0 else 0) -
          (if e0 ∉ E1 ∧ f1 b = u then g1n e0 else 0) = g1n e0 := by
        have hb' : ¬ (e0 ∉ E1 ∧ f1 b = u) := fun h => hb1u h.2
        rw [ite_eq_left ⟨h1not, hf1a⟩, ite_eq_right hb', sub_zero]
      have hR2 : (if e0 ∉ E2 ∧ f2 a = u then g2 e0 else 0) -
          (if e0 ∉ E2 ∧ f2 b = u then g2 e0 else 0) = -g2 e0 := by
        have ha' : ¬ (e0 ∉ E2 ∧ f2 a = u) := fun h => ha2u h.2
        rw [ite_eq_right ha', ite_eq_left ⟨h2not, hf2b⟩, zero_sub]
      rw [hL, hR1, hR2, hseam, add_neg_cancel]
    · rw [hhd, htl, ite_eq_right h1not]
      have hL : (if b = u then g1n e0 else 0) - (if a = u then g1n e0 else 0) = 0 := by
        rw [ite_eq_right hbu, ite_eq_right hau, sub_self]
      have hR1 : (if e0 ∉ E1 ∧ f1 b = u then g1n e0 else 0) -
          (if e0 ∉ E1 ∧ f1 a = u then g1n e0 else 0) = -g1n e0 := by
        have hb' : ¬ (e0 ∉ E1 ∧ f1 b = u) := fun h => hb1u h.2
        rw [ite_eq_right hb', ite_eq_left ⟨h1not, hf1a⟩, zero_sub]
      have hR2 : (if e0 ∉ E2 ∧ f2 b = u then g2 e0 else 0) -
          (if e0 ∉ E2 ∧ f2 a = u then g2 e0 else 0) = g2 e0 := by
        have ha' : ¬ (e0 ∉ E2 ∧ f2 a = u) := fun h => ha2u h.2
        rw [ite_eq_left ⟨h2not, hf2b⟩, ite_eq_right ha', sub_zero]
      rw [hL, hR1, hR2, hseam, neg_add_cancel]

theorem seymour_glue_two_contractions_of_root_interface
    {α β : Type*} [DecidableEq α] [DecidableEq β]
    (G : Graph α β) (hE : E(G).Finite) (u : α)
    (V1 V2 : Set α) (E1 E2 : Set β) (e0 : β) (f1 f2 : α → α)
    [DecidablePred (fun e : β => e ∈ E(G))]
    [DecidablePred (fun e : β => e ∈ E1)]
    [DecidablePred (fun e : β => e ∈ E2)]
    (hsplit : V1 ∪ V2 ∪ {u} = V(G)) (hdisj : Disjoint V1 V2)
    (hu1 : u ∉ V1) (hu2 : u ∉ V2)
    (hEsplit : E(G) = E1 ∪ E2 ∪ {e0}) (hE12 : Disjoint E1 E2)
    (he0 : e0 ∉ E1 ∪ E2)
    (he0cross : ∃ a b : α, G.IsLink e0 a b ∧ a ∈ V1 ∧ b ∈ V2)
    (hE1 : ∀ e ∈ E1, ∀ a b : α, G.IsLink e a b →
      (a ∈ V1 ∨ a = u) ∧ (b ∈ V1 ∨ b = u))
    (hE2 : ∀ e ∈ E2, ∀ a b : α, G.IsLink e a b →
      (a ∈ V2 ∨ a = u) ∧ (b ∈ V2 ∨ b = u))
    (hf1 : ∀ y, (y ∈ V1 ∨ y = u) → f1 y = u)
    (hf1' : ∀ y, y ∉ V1 → y ≠ u → f1 y = y)
    (hf2 : ∀ y, (y ∈ V2 ∨ y = u) → f2 y = u)
    (hf2' : ∀ y, y ∉ V2 → y ≠ u → f2 y = y)
    (hd tl : β → α) (horient : ∀ e ∈ E(G), G.IsLink e (tl e) (hd e))
    (g1 g2 : β → ZMod 2 × ZMod 3)
    (hg1 : ∀ e ∈ E(G), e ∉ E1 → g1 e ≠ 0)
    (hqc1 : ∀ x ∈ f1 '' V(G),
      (∑ᶠ (e : β) (_ : e ∈ E(G) ∧ e ∉ E1 ∧ f1 (hd e) = x), g1 e) =
        ∑ᶠ (e : β) (_ : e ∈ E(G) ∧ e ∉ E1 ∧ f1 (tl e) = x), g1 e)
    (hroot1 : ∀ e ∈ E(G), e ∉ E1 → ∀ a b : α, G.IsLink e a b →
      f1 a = u → (g1 e).1 = 0)
    (hg2 : ∀ e ∈ E(G), e ∉ E2 → g2 e ≠ 0)
    (hqc2 : ∀ x ∈ f2 '' V(G),
      (∑ᶠ (e : β) (_ : e ∈ E(G) ∧ e ∉ E2 ∧ f2 (hd e) = x), g2 e) =
        ∑ᶠ (e : β) (_ : e ∈ E(G) ∧ e ∉ E2 ∧ f2 (tl e) = x), g2 e)
    (hroot2 : ∀ e ∈ E(G), e ∉ E2 → ∀ a b : α, G.IsLink e a b →
      f2 a = u → (g2 e).1 = 0)
    (hR01 : ∀ (g1n g : β → ZMod 2 × ZMod 3),
      (∀ e ∈ E(G),
        (if hd e = u then g e else 0) - (if tl e = u then g e else 0) =
          ((if e ∉ E1 ∧ f1 (hd e) = u then g1n e else 0) -
            (if e ∉ E1 ∧ f1 (tl e) = u then g1n e else 0)) +
          ((if e ∉ E2 ∧ f2 (hd e) = u then g2 e else 0) -
            (if e ∉ E2 ∧ f2 (tl e) = u then g2 e else 0))) →
      ((∑ᶠ (e : β) (_ : e ∈ E(G) ∧ e ∉ E1 ∧ f1 (hd e) = u), g1n e) =
        ∑ᶠ (e : β) (_ : e ∈ E(G) ∧ e ∉ E1 ∧ f1 (tl e) = u), g1n e) →
      ((∑ᶠ (e : β) (_ : e ∈ E(G) ∧ e ∉ E2 ∧ f2 (hd e) = u), g2 e) =
        ∑ᶠ (e : β) (_ : e ∈ E(G) ∧ e ∉ E2 ∧ f2 (tl e) = u), g2 e) →
      (∑ᶠ (e : β) (_ : e ∈ E(G) ∧ hd e = u), g e) =
        ∑ᶠ (e : β) (_ : e ∈ E(G) ∧ tl e = u), g e) :
    ∃ g : β → ZMod 2 × ZMod 3, (∀ e ∈ E(G), g e ≠ 0) ∧
      (∀ v ∈ V(G),
        (∑ᶠ (e : β) (_ : e ∈ E(G) ∧ hd e = v), g e) =
          ∑ᶠ (e : β) (_ : e ∈ E(G) ∧ tl e = v), g e) ∧
      (∀ e ∈ E(G), ∀ x, G.IsLink e u x → (g e).1 = 0) := by
  classical
  -- The finiteness of the edge set is not needed: every sum is a `finsum`, which vanishes on an
  -- infinite support, so the gluing argument carries no finiteness hypothesis.
  have _hE : E(G).Finite := hE
  have he0E : e0 ∈ E(G) := by
    rw [hEsplit]
    simp only [Set.mem_union, Set.mem_singleton_iff]
    exact Or.inr trivial
  obtain ⟨a, b, hab, ha, hb⟩ := he0cross
  have he01 : e0 ∉ E1 := fun h => he0 (Or.inl h)
  have he02 : e0 ∉ E2 := fun h => he0 (Or.inr h)
  have hf1u : f1 u = u := hf1 u (Or.inr rfl)
  have hf2u : f2 u = u := hf2 u (Or.inr rfl)
  have hroot1e : (g1 e0).1 = 0 := hroot1 e0 he0E he01 a b hab (hf1 a (Or.inl ha))
  have hroot2e : (g2 e0).1 = 0 := hroot2 e0 he0E he02 b a hab.symm (hf2 b (Or.inl hb))
  have hseam : g2 e0 = g1 e0 ∨ g2 e0 = -g1 e0 :=
    seymour_glue_seam_sign (g1 e0) (g2 e0) (hg1 e0 he0E he01) (hg2 e0 he0E he02)
      hroot1e hroot2e
  have hnorm : ∃ g1n : β → ZMod 2 × ZMod 3,
      g1n e0 = g2 e0 ∧
      (∀ e ∈ E(G), e ∉ E1 → g1n e ≠ 0) ∧
      (∀ x ∈ f1 '' V(G),
        (∑ᶠ (e : β) (_ : e ∈ E(G) ∧ e ∉ E1 ∧ f1 (hd e) = x), g1n e) =
          ∑ᶠ (e : β) (_ : e ∈ E(G) ∧ e ∉ E1 ∧ f1 (tl e) = x), g1n e) ∧
      (∀ e ∈ E(G), e ∉ E1 → ∀ a' b' : α, G.IsLink e a' b' →
        f1 a' = u → (g1n e).1 = 0) := by
    by_cases hsame : g2 e0 = g1 e0
    · exact ⟨g1, hsame.symm, hg1, hqc1, hroot1⟩
    · have hneg : g2 e0 = -g1 e0 := hseam.resolve_left hsame
      refine ⟨fun e => -g1 e, hneg.symm, ?_, ?_, ?_⟩
      · intro e he he1
        exact neg_ne_zero.mpr (hg1 e he he1)
      · intro x hx
        simpa only [finsum_neg_distrib] using congrArg Neg.neg (hqc1 x hx)
      · intro e he he1 a' b' hlink hfa
        change -(g1 e).1 = 0
        rw [hroot1 e he he1 a' b' hlink hfa, neg_zero]
  obtain ⟨g1n, hg1nE0, hg1n_nz, hg1n_qc, hg1n_root⟩ := hnorm
  obtain ⟨hg_nz, hg_root, hg_seam⟩ :=
    seymour_glue_piecewise_flow_data (G := G) (u := u) (E := E(G)) (ES := E1) (ET := E2)
      (e0 := e0) hE12 he0 f2 f1 g2 g1n hg2 hg1n_nz hroot2 hg1n_root hf2u hf1u hg1nE0
  have hcons1 : ∀ v ∈ V1,
      (∑ᶠ (e : β) (_ : e ∈ E(G) ∧ hd e = v), (if e ∈ E1 then g2 e else g1n e)) =
        ∑ᶠ (e : β) (_ : e ∈ E(G) ∧ tl e = v), (if e ∈ E1 then g2 e else g1n e) := by
    intro v hv
    exact seymour_glue_conservation_on_split_side (G := G) (u := u) (S := V1) (T := V2)
      (ES := E1) (ET := E2) (e0 := e0) (f := f2) hsplit hdisj hu1 hEsplit he0 hE2
      hf2 hf2' hd tl horient (fun e => if e ∈ E1 then g2 e else g1n e) g2 g1n
      (fun e _ => rfl) hg1nE0 hqc2 v hv
  have hcons2 : ∀ v ∈ V2,
      (∑ᶠ (e : β) (_ : e ∈ E(G) ∧ hd e = v), (if e ∈ E1 then g2 e else g1n e)) =
        ∑ᶠ (e : β) (_ : e ∈ E(G) ∧ tl e = v), (if e ∈ E1 then g2 e else g1n e) := by
    intro v hv
    refine seymour_glue_conservation_on_split_side (G := G) (u := u) (S := V2) (T := V1)
      (ES := E2) (ET := E1) (e0 := e0) (f := f1) ?_ hdisj.symm hu2 ?_ ?_ hE1 hf1 hf1'
      hd tl horient (fun e => if e ∈ E1 then g2 e else g1n e) g1n g2 ?_ hg1nE0.symm
      hg1n_qc v hv
    · rw [Set.union_comm V2 V1]
      exact hsplit
    · rw [Set.union_comm E2 E1]
      exact hEsplit
    · rw [Set.union_comm E2 E1]
      exact he0
    · intro e he
      by_cases he1 : e ∈ E1
      · have he2 : e ∉ E2 := fun h => (Set.disjoint_left.mp hE12 he1) h
        rw [ite_eq_left he1, ite_eq_right he2]
      · by_cases he2 : e ∈ E2
        · rw [ite_eq_right he1, ite_eq_left he2]
        · have h0 : e = e0 := by
            have h := he
            rw [hEsplit] at h
            rcases h with (h1 | h2) | h0
            · exact (he1 h1).elim
            · exact (he2 h2).elim
            · exact h0
          subst e
          rw [ite_eq_right he1, ite_eq_right he2, hg1nE0]
  have huG : u ∈ V(G) := by
    rw [← hsplit]
    exact Or.inr rfl
  have himage1 : u ∈ f1 '' V(G) := ⟨u, huG, hf1u⟩
  have himage2 : u ∈ f2 '' V(G) := ⟨u, huG, hf2u⟩
  have hbal1 : (∑ᶠ (e : β) (_ : e ∈ E(G) ∧ e ∉ E1 ∧ f1 (hd e) = u), g1n e) =
      ∑ᶠ (e : β) (_ : e ∈ E(G) ∧ e ∉ E1 ∧ f1 (tl e) = u), g1n e :=
    hg1n_qc u himage1
  have hbal2 : (∑ᶠ (e : β) (_ : e ∈ E(G) ∧ e ∉ E2 ∧ f2 (hd e) = u), g2 e) =
      ∑ᶠ (e : β) (_ : e ∈ E(G) ∧ e ∉ E2 ∧ f2 (tl e) = u), g2 e :=
    hqc2 u himage2
  have hedge := seymour_glue_root_delta_edgewise (G := G) (u := u) (V1 := V1) (V2 := V2)
    (E1 := E1) (E2 := E2) (e0 := e0) hdisj hu1 hu2 hEsplit hE12 he0 ⟨a, b, hab, ha, hb⟩ hE1 hE2
    f1 f2 hf1 hf1' hf2 hf2' hd tl horient g1n g2 hg1nE0
  have hconsu := hR01 g1n (fun e => if e ∈ E1 then g2 e else g1n e) hedge hbal1 hbal2
  refine ⟨fun e => if e ∈ E1 then g2 e else g1n e, hg_nz, ?_, hg_root⟩
  intro v hv
  have hmem : v ∈ V1 ∨ v ∈ V2 ∨ v = u := by
    have h : v ∈ V1 ∪ V2 ∪ {u} := by
      rw [hsplit]
      exact hv
    rcases h with (hv1 | hv2) | hvu
    · exact Or.inl hv1
    · exact Or.inr (Or.inl hv2)
    · exact Or.inr (Or.inr hvu)
  rcases hmem with hv1 | hv2 | hvu
  · exact hcons1 v hv1
  · exact hcons2 v hv2
  · subst v
    exact hconsu

end Graph
