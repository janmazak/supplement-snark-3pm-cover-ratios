module

public import Mathlib.Data.Rat.Lemmas
public import Mathlib.Algebra.Order.Field.Rat
public import Mathlib.Data.Finset.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import SnarkBounds.Basic
public import SnarkBounds.Boundary
public import SnarkBounds.FractionalMatching
public import SnarkBounds.EdmondsAxiom
public import SnarkBounds.Arithmetic
public import SnarkBounds.NoCyclicFive
public import SnarkBounds.CyclePacking
public import SnarkBounds.StructuralBoundary
public import Cubic.Matching.External.Edmonds
public import Cubic.Basic
public import Lean.Elab.Tactic.Omega
public import Mathlib.Tactic.Cases

@[expose] public section


open Finset SimpleGraph

namespace SnarkBounds

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The induced subgraph on vertex set X is acyclic (a forest). -/
def ShoreIsAcyclic (G : SimpleGraph V) (X : Finset V) : Prop :=
  (G.induce (X : Set V)).IsAcyclic

/-- The induced subgraph on vertex set X contains at least one cycle. -/
def ShoreContainsCycle (G : SimpleGraph V) (X : Finset V) : Prop :=
  ¬ ShoreIsAcyclic G X

/-- A boundary cut is cyclic if both induced shores contain a cycle. -/
def IsCyclicBoundary (G : SimpleGraph V) (X : Finset V) : Prop :=
  ShoreContainsCycle G X ∧ ShoreContainsCycle G (Finset.univ \ X)

/-- A cubic graph has cyclic odd edge-connectivity at least 2r + 1 if every cyclic
    odd boundary other than a 3-cut has size at least 2r + 1. -/
def CyclicOddCutAtLeast (G : SimpleGraph V) [DecidableRel G.Adj] (r : ℕ) : Prop :=
  ∀ X : Finset V, Odd X.card → IsCyclicBoundary G X → (SimpleGraph.edgeBoundary G X).card ≠ 3 →
    (SimpleGraph.edgeBoundary G X).card ≥ 2 * r + 1

/-- Sparse shore condition for 5-cuts: at least one shore has fewer internal edges than vertices. -/
def HasSparseShoreFiveCuts (G : SimpleGraph V) [DecidableRel G.Adj] : Prop :=
  ∀ X : Finset V, Odd X.card → (SimpleGraph.edgeBoundary G X).card = 5 →
    (SimpleGraph.internalEdges G X).card < X.card ∨
    (SimpleGraph.internalEdges G (Finset.univ \ X)).card < (Finset.univ \ X).card

/-- The actual paper-facing forest-shore hypothesis: every odd 5-boundary has at least
    one acyclic induced shore. -/
def HasAcyclicShoreFiveCuts (G : SimpleGraph V) [DecidableRel G.Adj] : Prop :=
  ∀ X : Finset V, Odd X.card → (SimpleGraph.edgeBoundary G X).card = 5 →
    ShoreIsAcyclic G X ∨ ShoreIsAcyclic G (Finset.univ \ X)

/-- Work Package 0B: Cyclic odd edge-connectivity at least 7 (level r = 3) implies HasAcyclicShoreFiveCuts. -/
theorem hasAcyclicShoreFiveCuts_of_cyclicOddCutAtLeast3 (G : SimpleGraph V) [DecidableRel G.Adj]
    (hCyc : CyclicOddCutAtLeast G 3) : HasAcyclicShoreFiveCuts G := by
  intro X hX h5
  by_contra h_not
  push Not at h_not
  have h_cyc : IsCyclicBoundary G X := ⟨h_not.1, h_not.2⟩
  have h_ne3 : (SimpleGraph.edgeBoundary G X).card ≠ 3 := by omega
  have h_ge7 := hCyc X hX h_cyc h_ne3
  omega

/-- A subgraph of an acyclic graph is acyclic. -/
lemma isAcyclic_of_le {W : Type*} {H H' : SimpleGraph W} (hle : H ≤ H') (hH' : H'.IsAcyclic) :
    H.IsAcyclic := by
  intro u p hp
  exact hH' (p.mapLe hle) (hp.mapLe hle)

/-- An induced subgraph of an acyclic graph is acyclic. -/
lemma isAcyclic_induce {W : Type*} (H : SimpleGraph W) (hH : H.IsAcyclic) (s : Set W) :
    (H.induce s).IsAcyclic := by
  intro u p hp
  have h_inj : Function.Injective (Embedding.induce s : H.induce s ↪g H) := Subtype.val_injective
  have h_cyc : (p.map (Embedding.induce s).toHom).IsCycle :=
    (Walk.isCycle_map_iff_of_injective h_inj).mpr hp
  exact hH (p.map (Embedding.induce s).toHom) h_cyc

/-- Auxiliary strong induction: an acyclic finite simple graph on n vertices has strictly fewer than n edges. -/
lemma card_edgeFinset_lt_card_of_isAcyclic_aux (n : ℕ) :
    ∀ (W : Type*) [Fintype W] [DecidableEq W] (H : SimpleGraph W) [DecidableRel H.Adj],
      Fintype.card W = n → H.IsAcyclic → 0 < n → H.edgeFinset.card < n := by
  induction' n using Nat.strong_induction_on with n ih
  intro W' _ _ H' _ hW' hA' hn_pos'
  classical
  by_cases hConn : H'.Connected
  · have hTree : H'.IsTree := ⟨hConn, hA'⟩
    have hCard := hTree.card_edgeFinset
    omega
  · have : Nonempty W' := Fintype.card_pos_iff.mp (hW' ▸ hn_pos')
    have hNotPre : ¬ H'.Preconnected := by
      intro hPre
      exact hConn ⟨hPre⟩
    simp only [Preconnected, not_forall] at hNotPre
    rcases hNotPre with ⟨u, v, huv⟩
    let S : Finset W' := Finset.univ.filter (fun w => H'.Reachable u w)
    have huS : u ∈ S := by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, S]
      exact Reachable.refl u
    have hvSc : v ∉ S := by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, S]
      exact huv
    have hS_pos : 0 < S.card := Finset.card_pos.mpr ⟨u, huS⟩
    have hS_lt : S.card < n := by
      have hsub : S ⊂ Finset.univ := Finset.ssubset_iff_subset_ne.mpr
        ⟨Finset.subset_univ S, fun h => hvSc (by rw [h]; exact Finset.mem_univ v)⟩
      have := Finset.card_lt_card hsub
      rw [Finset.card_univ, hW'] at this
      exact this
    have hSc_pos : 0 < (Finset.univ \ S).card := by
      have : v ∈ (Finset.univ \ S) := Finset.mem_sdiff.mpr ⟨Finset.mem_univ v, hvSc⟩
      exact Finset.card_pos.mpr ⟨v, this⟩
    have hSc_lt : (Finset.univ \ S).card < n := by
      have hsub : (Finset.univ \ S) ⊂ Finset.univ := Finset.ssubset_iff_subset_ne.mpr
        ⟨Finset.subset_univ _, fun h => by
          have : u ∈ (Finset.univ \ S) := by rw [h]; exact Finset.mem_univ u
          exact (Finset.mem_sdiff.mp this).2 huS⟩
      have := Finset.card_lt_card hsub
      rw [Finset.card_univ, hW'] at this
      exact this
    let W1 := {w : W' // w ∈ S}
    let W2 := {w : W' // w ∉ S}
    let H1 := H'.induce (S : Set W')
    let H2 := H'.induce (Sᶜ : Set W')
    have hA1 : H1.IsAcyclic := isAcyclic_induce H' hA' (S : Set W')
    have hA2 : H2.IsAcyclic := isAcyclic_induce H' hA' (Sᶜ : Set W')
    have hCard1 : Fintype.card W1 = S.card := Fintype.card_coe S
    have hCard2 : Fintype.card W2 = (Finset.univ \ S).card := by
      rw [Fintype.card_subtype]
      have : (Finset.univ.filter (fun w => w ∉ S)) = (Finset.univ \ S) := by
        ext w; simp
      rw [this]
    have ih1 : H1.edgeFinset.card < S.card := ih S.card hS_lt W1 H1 hCard1 hA1 hS_pos
    have ih2 : H2.edgeFinset.card < (Finset.univ \ S).card := ih (Finset.univ \ S).card hSc_lt W2 H2 hCard2 hA2 hSc_pos
    let g1 : Sym2 W1 → Sym2 W' := Sym2.map Subtype.val
    let g2 : Sym2 W2 → Sym2 W' := Sym2.map Subtype.val
    have h_edge_split : H'.edgeFinset.card ≤ H1.edgeFinset.card + H2.edgeFinset.card := by
      have h_cover : ∀ e ∈ H'.edgeFinset, e ∈ H1.edgeFinset.image g1 ∨ e ∈ H2.edgeFinset.image g2 := by
        intro e he
        rw [SimpleGraph.mem_edgeFinset] at he
        induction e using Sym2.ind with
        | _ x y =>
          by_cases hx : x ∈ S
          · have hy : y ∈ S := by
              simp only [Finset.mem_filter, Finset.mem_univ, true_and, S] at hx ⊢
              exact Reachable.trans hx he.reachable
            have he1 : (s(⟨x, hx⟩, ⟨y, hy⟩) : Sym2 W1) ∈ H1.edgeFinset := by
              rw [SimpleGraph.mem_edgeFinset]; exact he
            left
            exact Finset.mem_image.mpr ⟨s(⟨x, hx⟩, ⟨y, hy⟩), he1, rfl⟩
          · have hy : y ∉ S := by
              intro hy_in
              simp only [Finset.mem_filter, Finset.mem_univ, true_and, S] at hy_in
              have hx_reach : H'.Reachable u x := Reachable.trans hy_in he.symm.reachable
              exact hx (Finset.mem_filter.mpr ⟨Finset.mem_univ x, hx_reach⟩)
            have hx_not : (x ∈ (Sᶜ : Set W')) := hx
            have hy_not : (y ∈ (Sᶜ : Set W')) := hy
            have he2 : (s(⟨x, hx_not⟩, ⟨y, hy_not⟩) : Sym2 W2) ∈ H2.edgeFinset := by
              rw [SimpleGraph.mem_edgeFinset]; exact he
            right
            exact Finset.mem_image.mpr ⟨s(⟨x, hx_not⟩, ⟨y, hy_not⟩), he2, rfl⟩
      have h_union : H'.edgeFinset ⊆ (H1.edgeFinset.image g1) ∪ (H2.edgeFinset.image g2) := by
        intro e he
        rcases h_cover e he with h1 | h2
        · exact Finset.mem_union_left _ h1
        · exact Finset.mem_union_right _ h2
      have h_le := Finset.card_le_card h_union
      have h_u_le := Finset.card_union_le (H1.edgeFinset.image g1) (H2.edgeFinset.image g2)
      have h_im1 := Finset.card_image_le (s := H1.edgeFinset) (f := g1)
      have h_im2 := Finset.card_image_le (s := H2.edgeFinset) (f := g2)
      exact h_le.trans (h_u_le.trans (Nat.add_le_add h_im1 h_im2))
    have h_sum_cards : S.card + (Finset.univ \ S).card = n := by
      rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, hW']
      omega
    omega

/-- An acyclic finite simple graph has strictly fewer edges than vertices, provided |V| > 0. -/
theorem card_edgeFinset_lt_card_of_isAcyclic {W : Type*} [Fintype W] [DecidableEq W]
    (H : SimpleGraph W) [DecidableRel H.Adj] (hA : H.IsAcyclic) (hn_pos : 0 < Fintype.card W) :
    H.edgeFinset.card < Fintype.card W :=
  card_edgeFinset_lt_card_of_isAcyclic_aux (Fintype.card W) W H rfl hA hn_pos

lemma internalEdges_card_eq_induce_edgeFinset_card (G : SimpleGraph V) [DecidableRel G.Adj] (X : Finset V) :
    (G.edgeFinset.filter (fun e => ∀ u ∈ e, u ∈ X)).card = (G.induce (X : Set V)).edgeFinset.card := by
  classical
  let W := {x : V // x ∈ X}
  let H := G.induce (X : Set V)
  let g : Sym2 W → Sym2 V := Sym2.map Subtype.val
  have h_inj : Function.Injective g := Sym2.map.injective Subtype.val_injective
  have h_bij : (G.edgeFinset.filter (fun e => ∀ u ∈ e, u ∈ X)) = H.edgeFinset.image g := by
    ext e
    simp only [Finset.mem_filter, SimpleGraph.mem_edgeFinset, Finset.mem_image]
    induction e using Sym2.ind with
    | _ x y =>
      simp only [g, SimpleGraph.mem_edgeSet, Sym2.mem_iff, forall_eq_or_imp, forall_eq]
      constructor
      · rintro ⟨hadj, hx, hy⟩
        exact ⟨s(⟨x, hx⟩, ⟨y, hy⟩), hadj, rfl⟩
      · rintro ⟨eH, heH, heq⟩
        induction eH using Sym2.ind with
        | _ a b =>
          simp only [Sym2.map_mk, Sym2.eq_iff] at heq
          rcases heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact ⟨heH, a.2, b.2⟩
          · exact ⟨heH.symm, b.2, a.2⟩
  rw [h_bij, Finset.card_image_of_injective _ h_inj]

/-- An acyclic shore with strictly positive cardinality has strictly fewer internal edges than vertices. -/
theorem internalEdges_lt_card_of_acyclic_of_pos (G : SimpleGraph V) [DecidableRel G.Adj] (X : Finset V)
    (hPos : 0 < X.card) (hAcyclic : ShoreIsAcyclic G X) :
    (SimpleGraph.internalEdges G X).card < X.card := by
  dsimp [ShoreIsAcyclic] at hAcyclic
  dsimp [SimpleGraph.internalEdges]
  let H := G.induce (X : Set V)
  have hW : Fintype.card (X : Set V) = X.card := Fintype.card_coe X
  have hPosW : 0 < Fintype.card (X : Set V) := by rw [hW]; exact hPos
  have hLt : H.edgeFinset.card < Fintype.card (X : Set V) := card_edgeFinset_lt_card_of_isAcyclic H hAcyclic hPosW
  have hEq := internalEdges_card_eq_induce_edgeFinset_card G X
  rw [hEq, ← hW]
  exact hLt

/-- An acyclic shore of odd size has strictly fewer internal edges than vertices. -/
theorem internalEdges_lt_card_of_acyclic (G : SimpleGraph V) [DecidableRel G.Adj] (X : Finset V)
    (hOdd : Odd X.card) (hAcyclic : ShoreIsAcyclic G X) :
    (SimpleGraph.internalEdges G X).card < X.card := by
  have hPos : 0 < X.card := by rcases hOdd with ⟨k, hk⟩; omega
  exact internalEdges_lt_card_of_acyclic_of_pos G X hPos hAcyclic

/-- For any cubic graph G and non-empty acyclic set X, the boundary has size at least |X| + 2. -/
lemma card_boundary_ge_of_isAcyclic_of_cubic (G : SimpleGraph V) [DecidableRel G.Adj]
    (hC : IsCubic G) (X : Finset V) (hPos : 0 < X.card) (hAcyclic : (G.induce (X : Set V)).IsAcyclic) :
    X.card + 2 ≤ (SimpleGraph.edgeBoundary G X).card := by
  have hLt := internalEdges_lt_card_of_acyclic_of_pos G X hPos hAcyclic
  have hSum := cubic_degree_sum G hC X
  omega

/-- Theorem: An acyclic shore condition implies the sparse-shore condition. -/
theorem hasSparseShoreFiveCuts_of_hasAcyclicShoreFiveCuts
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (h : HasAcyclicShoreFiveCuts G) :
    HasSparseShoreFiveCuts G := by
  intro X hX h5
  have hX_pos : 0 < X.card := by rcases hX with ⟨k, hk⟩; omega
  have hCompl_pos : 0 < (Finset.univ \ X).card := by
    by_contra h_zero
    have h_empty : Finset.univ \ X = ∅ := Finset.card_eq_zero.mp (by omega)
    have h_bnd_empty : SimpleGraph.edgeBoundary G (Finset.univ \ X) = ∅ := by
      ext e; simp [SimpleGraph.edgeBoundary, h_empty]
    rw [boundary_compl G X] at h_bnd_empty
    have : (SimpleGraph.edgeBoundary G X).card = 0 := by rw [h_bnd_empty, Finset.card_empty]
    omega
  rcases h X hX h5 with hAcyclic | hAcyclic_compl
  · left
    exact internalEdges_lt_card_of_acyclic_of_pos G X hX_pos hAcyclic
  · right
    exact internalEdges_lt_card_of_acyclic_of_pos G (Finset.univ \ X) hCompl_pos hAcyclic_compl

/-- Lemma 1B.1: If a perfect matching contains all edges of an edge boundary,
    the induced subgraph on that shore contains at least |X| internal edges. -/
lemma internal_edges_ge_card_of_crossing_full (G : SimpleGraph V) [DecidableRel G.Adj]
    (hC : IsCubic G) (M : Cubic.Matching.PerfectMatchingEdges G) (X : Finset V)
    (k : ℕ) (h_bnd : (SimpleGraph.edgeBoundary G X).card = k)
    (h_cross : crossingCard G M.val X = k) :
    (SimpleGraph.internalEdges G X).card ≥ X.card := by
  classical
  let E_int := SimpleGraph.internalEdges G X
  let E_non := E_int \ M.val
  have h_bnd_sub : SimpleGraph.edgeBoundary G X ⊆ M.val := by
    dsimp [crossingCard] at h_cross
    have : SimpleGraph.edgeBoundary G X ∩ M.val = SimpleGraph.edgeBoundary G X := by
      apply eq_of_subset_of_card_le inter_subset_left
      rw [h_bnd, inter_comm, h_cross]
    rw [← this]
    exact inter_subset_right
  have h_v_deg : ∀ v ∈ X, ((E_non.filter (fun e => v ∈ e)).card : ℕ) = 2 := by
    intro v hv
    obtain ⟨eM, heM⟩ : ∃ eM, (M.val.filter (fun e => v ∈ e)) = {eM} := by
      have := M.property.2 v; rw [card_eq_one] at this; exact this
    have heM_in : eM ∈ M.val ∧ v ∈ eM := by
      have : eM ∈ {eM} := mem_singleton_self eM; rw [← heM] at this; exact mem_filter.mp this
    have h_eq_sets : (E_non.filter (fun e => v ∈ e)) = ((G.edgeFinset.filter (fun e => v ∈ e)) \ {eM}) := by
      ext e
      simp only [mem_filter, mem_sdiff, mem_singleton, E_non, E_int, SimpleGraph.internalEdges]
      constructor
      · rintro ⟨⟨⟨heG, _⟩, heM_not⟩, hve⟩
        refine ⟨⟨heG, hve⟩, ?_⟩
        rintro rfl; exact heM_not heM_in.1
      · rintro ⟨⟨heG, hve⟩, he_ne_eM⟩
        have he_notM : e ∉ M.val := by
          intro h; have : e ∈ M.val.filter (fun e => v ∈ e) := mem_filter.mpr ⟨h, hve⟩
          rw [heM, mem_singleton] at this; exact he_ne_eM this
        have he_not_bnd : e ∉ SimpleGraph.edgeBoundary G X := by
          intro h; exact he_notM (h_bnd_sub h)
        have he_int : ∀ u ∈ e, u ∈ X := by
          intro u hu
          by_cases huv : u = v
          · subst huv; exact hv
          · have h_e_eq : s(v, u) = e := by
              induction e using Sym2.ind with
              | _ x y =>
                simp only [Sym2.mem_iff] at hu hve
                rcases hve with rfl | rfl <;> rcases hu with rfl | rfl
                · contradiction
                · rfl
                · rw [Sym2.eq_swap]
                · contradiction
            by_contra huX
            have h_bnd : e ∈ SimpleGraph.edgeBoundary G X := by
              dsimp [SimpleGraph.edgeBoundary]
              rw [mem_filter]
              refine ⟨heG, ⟨v, hv, u, huX, h_e_eq.symm⟩⟩
            exact he_not_bnd h_bnd
        exact ⟨⟨⟨heG, he_int⟩, he_notM⟩, hve⟩
    rw [h_eq_sets]
    have h_card_inc : (G.edgeFinset.filter (fun e => v ∈ e)).card = 3 := hC v
    have h_sub_sing : ({eM} : Finset (Sym2 V)) ⊆ G.edgeFinset.filter (fun e => v ∈ e) := by
      simp only [singleton_subset_iff, mem_filter]; exact ⟨M.property.1 heM_in.1, heM_in.2⟩
    have h2 := Finset.card_sdiff_add_card_eq_card h_sub_sing
    have hs1 : ({eM} : Finset (Sym2 V)).card = 1 := Finset.card_singleton _
    omega
  have h_double_sum : (∑ v ∈ X, (E_non.filter (fun e => v ∈ e)).card) = 2 * X.card := by
    rw [Finset.sum_congr rfl h_v_deg, Finset.sum_const, smul_eq_mul, mul_comm]
  have h_sum_flip : (∑ v ∈ X, (E_non.filter (fun e => v ∈ e)).card) =
      ∑ v ∈ X, ∑ e ∈ E_non, (if v ∈ e then (1 : ℕ) else 0) := by
    apply Finset.sum_congr rfl; intro v _
    exact filter_card_eq_sum_ite E_non (fun e => v ∈ e)
  rw [h_sum_flip, Finset.sum_comm] at h_double_sum
  have h_edge_verts : ∀ e ∈ E_non, (∑ v ∈ X, (if v ∈ e then (1 : ℕ) else 0)) = 2 := by
    intro e he
    have he_int : e ∈ E_int := (mem_sdiff.mp he).1
    have he_decomp := mem_filter.mp he_int
    have heG : e ∈ G.edgeFinset := he_decomp.1
    have he_all : ∀ u ∈ e, u ∈ X := he_decomp.2
    rw [SimpleGraph.mem_edgeFinset] at heG
    induction e using Sym2.ind with
    | _ x y =>
      have hxy : x ≠ y := by intro h_eq; subst h_eq; exact heG.ne rfl
      have hxX : x ∈ X := he_all x (Sym2.mem_mk_left x y)
      have hyX : y ∈ X := he_all y (Sym2.mem_mk_right x y)
      have h_filt : (X.filter (fun v => v ∈ s(x, y))) = ({x, y} : Finset V) := by
        ext v; simp only [mem_filter, Sym2.mem_iff, mem_insert, mem_singleton]
        constructor
        · rintro ⟨_, hv⟩; exact hv
        · rintro (rfl | rfl) <;> exact ⟨by assumption, by simp⟩
      have h_sum_boole : (∑ v ∈ X, (if v ∈ s(x, y) then 1 else 0)) = ({x, y} : Finset V).card := by
        rw [← filter_card_eq_sum_ite X (fun v => v ∈ s(x, y)), h_filt]
      rw [h_sum_boole, card_pair hxy]
  rw [Finset.sum_congr rfl h_edge_verts, Finset.sum_const, smul_eq_mul] at h_double_sum
  have h_non_card : E_non.card = X.card := by omega
  have h_sub_int : E_non ⊆ E_int := sdiff_subset
  have h_le := card_le_card h_sub_int
  dsimp [E_int] at h_le
  omega

lemma internal_edges_ge_card_of_crossing_five (G : SimpleGraph V) [DecidableRel G.Adj]
    (hC : IsCubic G) (M : Cubic.Matching.PerfectMatchingEdges G) (X : Finset V)
    (h5 : (SimpleGraph.edgeBoundary G X).card = 5)
    (h_cross5 : crossingCard G M.val X = 5) :
    (SimpleGraph.internalEdges G X).card ≥ X.card :=
  internal_edges_ge_card_of_crossing_full G hC M X 5 h5 h_cross5

/-- Theorem 1B.2: The sparse-shore condition implies FiveBoundaryMatchingBound. -/
theorem fiveBoundaryMatchingBound_of_sparse_shores (G : SimpleGraph V) [DecidableRel G.Adj]
    (hC : IsCubic G) (hSparse : HasSparseShoreFiveCuts G) :
    FiveBoundaryMatchingBound G := by
  intro M X hX h5
  have h_odd := odd_crossingCard_of_odd G M X hX
  have h_le : crossingCard G M.val X ≤ (SimpleGraph.edgeBoundary G X).card := card_le_card inter_subset_right
  have h_mod : crossingCard G M.val X % 2 = 1 := Nat.odd_iff.mp h_odd
  by_contra! h_gt3
  have h_eq5 : crossingCard G M.val X = 5 := by
    have : crossingCard G M.val X ≤ 5 := by rw [← h5]; exact h_le
    omega
  rcases hSparse X hX h5 with hFX | hFcX
  · have h_ge := internal_edges_ge_card_of_crossing_five G hC M X h5 h_eq5
    omega
  · have h_compl_bnd : SimpleGraph.edgeBoundary G (Finset.univ \ X) = SimpleGraph.edgeBoundary G X := boundary_compl G X
    have h5_compl : (SimpleGraph.edgeBoundary G (Finset.univ \ X)).card = 5 := by rw [h_compl_bnd, h5]
    have h_cross_compl : crossingCard G M.val (Finset.univ \ X) = 5 := by
      dsimp [crossingCard]; rw [h_compl_bnd]; exact h_eq5
    have h_ge := internal_edges_ge_card_of_crossing_five G hC M (Finset.univ \ X) h5_compl h_cross_compl
    omega

/-- Every perfect matching in a cubic graph crosses an odd 3-cut with a sparse shore exactly once. -/
theorem crossingCard_eq_one_of_sparse_three (G : SimpleGraph V) [DecidableRel G.Adj]
    (hC : IsCubic G) (M : Cubic.Matching.PerfectMatchingEdges G) (X : Finset V) (hX : Odd X.card)
    (h3 : (SimpleGraph.edgeBoundary G X).card = 3)
    (hSparse : (SimpleGraph.internalEdges G X).card < X.card ∨
      (SimpleGraph.internalEdges G (Finset.univ \ X)).card < (Finset.univ \ X).card) :
    crossingCard G M.val X = 1 := by
  have h_odd := odd_crossingCard_of_odd G M X hX
  have h_le : crossingCard G M.val X ≤ (SimpleGraph.edgeBoundary G X).card := card_le_card inter_subset_right
  have h_mod : crossingCard G M.val X % 2 = 1 := Nat.odd_iff.mp h_odd
  have h_le3 : crossingCard G M.val X ≤ 3 := by rw [← h3]; exact h_le
  have h_cases : crossingCard G M.val X = 1 ∨ crossingCard G M.val X = 3 := by omega
  rcases h_cases with h1 | h3_eq
  · exact h1
  · rcases hSparse with hFX | hFcX
    · have h_ge := internal_edges_ge_card_of_crossing_full G hC M X 3 h3 h3_eq
      omega
    · have h_compl_bnd : SimpleGraph.edgeBoundary G (Finset.univ \ X) = SimpleGraph.edgeBoundary G X := boundary_compl G X
      have h3_compl : (SimpleGraph.edgeBoundary G (Finset.univ \ X)).card = 3 := by rw [h_compl_bnd, h3]
      have h_cross_compl : crossingCard G M.val (Finset.univ \ X) = 3 := by
        dsimp [crossingCard]; rw [h_compl_bnd]; exact h3_eq
      have h_ge := internal_edges_ge_card_of_crossing_full G hC M (Finset.univ \ X) 3 h3_compl h_cross_compl
      omega

/-- Headline 149/189 theorem under standard bridgeless and sparse-shore hypotheses. -/
theorem no_cyclic_five_149_189_structural (G : SimpleGraph V) [DecidableRel G.Adj]
    (hC : IsCubic G) (hB : SimpleGraph.HasNoBridge G) (hSparse : HasSparseShoreFiveCuts G) :
    ∃ M1 M2 M3 : Cubic.Matching.PerfectMatchingEdges G,
      189 * covered3Card G M1 M2 M3 ≥ 149 * G.edgeFinset.card := by
  have hOdd := oddBoundaryGeThree_of_hasNoBridge G hC hB
  have hFive := fiveBoundaryMatchingBound_of_sparse_shores G hC hSparse
  exact no_cyclic_five_149_189 G hC hOdd hFive

/-- Headline near-spanning cycle packing under standard bridgeless and sparse-shore hypotheses. -/
theorem near_spanning_cycle_packing_structural (G : SimpleGraph V) [DecidableRel G.Adj]
    (hC : IsCubic G) (hB : SimpleGraph.HasNoBridge G) (hSparse : HasSparseShoreFiveCuts G) :
    ∃ M1 M2 : Cubic.Matching.PerfectMatchingEdges G,
      7 * (symmDiffSupport G M1 M2).card ≥ 6 * Fintype.card V := by
  have hOdd := oddBoundaryGeThree_of_hasNoBridge G hC hB
  have hFive := fiveBoundaryMatchingBound_of_sparse_shores G hC hSparse
  exact near_spanning_cycle_packing G hC hOdd hFive

/-- Headline 149/189 theorem under standard bridgeless and cyclic odd edge-connectivity at least 7. -/
theorem no_cyclic_five_149_189_of_cyclicOddCutAtLeast3 (G : SimpleGraph V) [DecidableRel G.Adj]
    (hC : IsCubic G) (hB : SimpleGraph.HasNoBridge G) (hCyc : CyclicOddCutAtLeast G 3) :
    ∃ M1 M2 M3 : Cubic.Matching.PerfectMatchingEdges G,
      189 * covered3Card G M1 M2 M3 ≥ 149 * G.edgeFinset.card := by
  have hAcyclic := hasAcyclicShoreFiveCuts_of_cyclicOddCutAtLeast3 G hCyc
  have hSparse := hasSparseShoreFiveCuts_of_hasAcyclicShoreFiveCuts G hAcyclic
  exact no_cyclic_five_149_189_structural G hC hB hSparse

end SnarkBounds
