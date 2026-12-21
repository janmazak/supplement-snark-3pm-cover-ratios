module
public import Cubic.Multigraph.InducedCycle
public import Cubic.Multigraph.Handshake
public import Cubic.Multigraph.CutIdentity
public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
@[expose] public section

/-!
# Cycles on shores with many inner edges

`innerEdges G S` is the set of edges all of whose incident vertices lie in `S`; a loop counts once.
A finite vertex set `S` with at least as many inner edges as vertices contains an elementary
cycle of `G` (batch 2 item B3). For a cubic multigraph, a finite nonempty shore with at most one
boundary edge contains a cycle (batch 2 item B4), by the handshake identity
`3|S| = 2|inner S| + |δ S|`.

The forest bound and the handshake sum are private copies of CCI `Structure/Cut.lean` helpers
(the shared Handshake module supplies the selected-degree sums).
-/

namespace Graph

variable {α β : Type*} {G : Graph α β}

/-- Membership in `innerEdges` (shared with `CutIdentity`) in incidence form: every incident
vertex of the edge lies in `S`. -/
theorem mem_innerEdges {G : Graph α β} {S : Set α} {e : β} :
    e ∈ G.innerEdges S ↔ e ∈ E(G) ∧ ∀ x, G.Inc e x → x ∈ S := by
  constructor
  · rintro ⟨x, hx, y, hy, h⟩
    refine ⟨h.edge_mem, fun z hz => ?_⟩
    rcases hz.eq_or_eq_of_isLink h with rfl | rfl
    · exact hx
    · exact hy
  · rintro ⟨he, hS⟩
    obtain ⟨a, b, h⟩ := G.exists_isLink_of_mem_edgeSet he
    exact ⟨a, hS a h.inc_left, b, hS b h.inc_right, h⟩

/-- A loop at a vertex of a graph gives an elementary cycle on any shore containing that vertex. -/
theorem hasCycleOn_of_loop {S : Set α} {x : α} {e : β} (h : G.IsLink e x x)
    (hx : x ∈ S) : G.HasCycleOn S := by
  refine ⟨Graph.loopCycle h, fun z hz => ?_⟩
  have hz' : z ∈ (Graph.loopCycle h).walk.tails := by
    rw [Graph.Walk.Cycle.vertexSupport_eq_tails] at hz; exact hz
  simp only [Graph.loopCycle, Graph.Walk.tails, List.mem_cons, List.not_mem_nil, or_false] at hz'
  rw [hz']
  exact hx

/-- Two distinct parallel non-loop edges give an elementary digon on a shore containing both ends. -/
theorem hasCycleOn_of_digon {S : Set α} {x y : α} {e f : β} (he : G.IsLink e x y)
    (hf : G.IsLink f x y) (hef : e ≠ f) (hxy : x ≠ y) (hx : x ∈ S) (hy : y ∈ S) :
    G.HasCycleOn S := by
  refine ⟨Graph.parallelDigonCycle he hf hef hxy, fun z hz => ?_⟩
  have hz' : z ∈ (Graph.parallelDigonCycle he hf hef hxy).walk.tails := by
    rw [Graph.Walk.Cycle.vertexSupport_eq_tails] at hz; exact hz
  simp only [Graph.parallelDigonCycle, Graph.Walk.tails, List.mem_cons, List.not_mem_nil,
    or_false] at hz'
  rcases hz' with rfl | rfl
  · exact hx
  · exact hy

/-- The forest bound: an acyclic simple graph on a finite nonempty type has fewer edges than
vertices (CCI `natCard_edgeSet_lt_natCard_of_isAcyclic`). -/
theorem natCard_edgeSet_lt_natCard_of_isAcyclic {V : Type*} [Finite V] [Nonempty V]
    (H : SimpleGraph V) (hH : H.IsAcyclic) :
    Nat.card H.edgeSet < Nat.card V := by
  classical
  have hfin : Fintype V := Fintype.ofFinite V
  have htop : (SimpleGraph.completeGraph V).Connected := SimpleGraph.connected_top
  obtain ⟨F, hHF, -, hT⟩ := htop.exists_isTree_le_of_le_of_isAcyclic le_top hH
  have hsub : Nat.card H.edgeSet ≤ Nat.card F.edgeSet := by
    rw [Nat.card_coe_set_eq, Nat.card_coe_set_eq]
    exact Set.ncard_le_ncard (SimpleGraph.edgeSet_subset_edgeSet.mpr hHF) (Set.toFinite _)
  have htree : Nat.card F.edgeSet + 1 = Nat.card V := by
    rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, ← SimpleGraph.edgeFinset_card]
    exact hT.card_edgeFinset
  omega

open scoped Classical in
/-- Per-edge count of a shore: the incidence and loop indicators at the vertices of a finite
set `F` describing `S` sum to `2` for an inner edge, `1` for a boundary edge, and `0` otherwise. -/
private theorem shore_count (G : Graph α β) {e : β} (he : e ∈ E(G)) {S : Set α} (F : Finset α)
    (hF : ∀ x, x ∈ F ↔ x ∈ S) :
    (∑ x ∈ F, ((if G.Inc e x then 1 else 0) + (if G.IsLoopAt e x then 1 else 0) : ℕ)) =
      2 * (if e ∈ innerEdges G S then 1 else 0) + (if e ∈ G.edgeBoundary S then 1 else 0) := by
  classical
  by_cases hin : e ∈ innerEdges G S
  · have hinner : ∀ x, G.Inc e x → x ∈ S := (mem_innerEdges.1 hin).2
    have hbd : e ∉ G.edgeBoundary S := by
      rintro ⟨x, _, y, hy, hl⟩
      exact hy (hinner y ⟨x, hl.symm⟩)
    rw [ite_eq_left hin, ite_eq_right hbd, sum_inc_add_loop he F (fun x hx => (hF x).2 (hinner x hx))]
  · rw [ite_eq_right hin]
    by_cases hb : e ∈ G.edgeBoundary S
    · obtain ⟨x, hx, y, hy, hl⟩ := hb
      rw [ite_eq_left (show e ∈ G.edgeBoundary S from ⟨x, hx, y, hy, hl⟩)]
      have hnl : ¬ G.IsLoopAt e x := fun h => by
        rw [hl.right_unique h] at hy
        exact hy hx
      have hinc : G.Inc e x := hl.inc_left
      rw [Finset.sum_eq_single x]
      · simp [hinc, hnl]
      · intro z hz hzx
        have hzS : z ∈ S := (hF z).1 hz
        have hnI : ¬ G.Inc e z := by
          intro hzinc
          rcases hzinc.eq_or_eq_of_isLink hl with h | h
          · exact hzx h
          · rw [h] at hzS
            exact hy hzS
        have hnL : ¬ G.IsLoopAt e z := fun h => hnI ⟨z, h⟩
        simp [hnI, hnL]
      · intro hxF
        exact absurd ((hF x).2 hx) hxF
    · rw [ite_eq_right hb]
      apply Finset.sum_eq_zero
      intro z hz
      have hzS : z ∈ S := (hF z).1 hz
      have hnI : ¬ G.Inc e z := by
        intro hzinc
        obtain ⟨y, hyinc, hyS⟩ : ∃ y, G.Inc e y ∧ y ∉ S := by
          by_contra hcon
          push Not at hcon
          exact hin (mem_innerEdges.2 ⟨he, fun w hw => hcon w hw⟩)
        obtain ⟨w, hw⟩ := hzinc
        rcases hyinc.eq_or_eq_of_isLink hw with h | h
        · rw [h] at hyS
          exact hyS hzS
        · exact hb ⟨z, hzS, y, hyS, by rw [h]; exact hw⟩
      have hnL : ¬ G.IsLoopAt e z := fun h => hnI ⟨z, h⟩
      simp [hnI, hnL]

/-- Handshake on a finite shore: the degree sum over `S` is twice the inner edge count plus the
boundary count. Loops contribute `2` to the degree and `1` to the inner count. -/
private theorem sum_degree_eq_inner_add_boundary (G : Graph α β) (hE : E(G).Finite) {S : Set α}
    (hSf : S.Finite) :
    (∑ x ∈ hSf.toFinset, G.degree x) = 2 * (innerEdges G S).ncard + (G.edgeBoundary S).ncard := by
  classical
  have hF : ∀ x, x ∈ hSf.toFinset ↔ x ∈ S := fun x => hSf.mem_toFinset
  have hdeg : ∀ x, G.degree x =
      ∑ e ∈ hE.toFinset, ((if G.Inc e x then 1 else 0) + (if G.IsLoopAt e x then 1 else 0) : ℕ) :=
    fun x => (selectedDegree_edgeSet G x).symm.trans (selectedDegree_eq_sum hE x)
  have hcount : ∀ T : Set β, T ⊆ E(G) →
      (∑ e ∈ hE.toFinset, (if e ∈ T then 1 else 0 : ℕ)) = T.ncard := by
    intro T hT
    rw [Finset.sum_boole]
    have hTe : T = ↑(hE.toFinset.filter (· ∈ T)) := by
      ext e
      simp only [Finset.mem_coe, Finset.mem_filter, Set.Finite.mem_toFinset]
      exact ⟨fun h => ⟨hT h, h⟩, fun h => h.2⟩
    conv_rhs => rw [hTe]
    simp only [Set.ncard_coe_finset, Nat.cast_id]
  calc (∑ x ∈ hSf.toFinset, G.degree x)
      = ∑ x ∈ hSf.toFinset, ∑ e ∈ hE.toFinset,
          ((if G.Inc e x then 1 else 0) + (if G.IsLoopAt e x then 1 else 0) : ℕ) :=
        Finset.sum_congr rfl (fun x _ => hdeg x)
    _ = ∑ e ∈ hE.toFinset, ∑ x ∈ hSf.toFinset,
          ((if G.Inc e x then 1 else 0) + (if G.IsLoopAt e x then 1 else 0) : ℕ) :=
        Finset.sum_comm
    _ = ∑ e ∈ hE.toFinset,
          (2 * (if e ∈ innerEdges G S then 1 else 0) + (if e ∈ G.edgeBoundary S then 1 else 0) : ℕ) :=
        Finset.sum_congr rfl (fun e he =>
          shore_count G (hE.mem_toFinset.1 he) hSf.toFinset hF)
    _ = 2 * (∑ e ∈ hE.toFinset, (if e ∈ innerEdges G S then 1 else 0 : ℕ))
          + ∑ e ∈ hE.toFinset, (if e ∈ G.edgeBoundary S then 1 else 0 : ℕ) := by
        rw [Finset.sum_add_distrib, Finset.mul_sum]
    _ = 2 * (innerEdges G S).ncard + (G.edgeBoundary S).ncard := by
        rw [hcount (innerEdges G S) (fun e he => (mem_innerEdges.1 he).1),
          hcount (G.edgeBoundary S) (fun e he => Graph.edgeBoundary_subset (G := G) S he)]

/-- A finite shore `S ⊆ V(G)` with at least as many inner edges as vertices contains an
elementary cycle of `G` (CCI `hasCycleOn_of_card_le_innerEdges`, batch 2 item B3).

Proof: otherwise the simple graph induced on `S` is acyclic (B2), so its edge count is below
`|S|`. Each inner edge gives an edge of that induced graph: a loop or a parallel digon in `S`
would be an elementary cycle on `S`. -/
theorem hasCycleOn_of_card_le_innerEdges (G : Graph α β) {S : Set α}
    (hSf : S.Finite) (hS : S ⊆ V(G)) (hne : S.Nonempty)
    (hcard : S.ncard ≤ (innerEdges G S).ncard) : G.HasCycleOn S := by
  classical
  by_contra hno
  obtain ⟨a, ha⟩ := hne
  have hTf : {x : V(G) | (x : α) ∈ S}.Finite := hSf.preimage Subtype.val_injective.injOn
  have : Finite {x : V(G) | (x : α) ∈ S} := hTf.to_subtype
  have : Nonempty {x : V(G) | (x : α) ∈ S} := ⟨⟨⟨a, hS ha⟩, ha⟩⟩
  have hacyc : (G.toSimpleGraph.induce {x : V(G) | (x : α) ∈ S}).IsAcyclic := by
    by_contra hc
    exact hno (hasCycleOn_of_not_isAcyclic_induce G hc)
  have hfb := natCard_edgeSet_lt_natCard_of_isAcyclic _ hacyc
  have hcardT : Nat.card {x : V(G) | (x : α) ∈ S} = S.ncard := by
    let eqv : {x : V(G) | (x : α) ∈ S} ≃ S :=
      { toFun := fun x => ⟨x.1.1, x.2⟩
        invFun := fun a => ⟨⟨a.1, hS a.2⟩, a.2⟩
        left_inv := fun x => rfl
        right_inv := fun a => rfl }
    rw [Nat.card_congr eqv, Nat.card_coe_set_eq]
  have hends : ∀ e ∈ innerEdges G S, ∃ x y : V(G), G.IsLink e x y := by
    intro e he
    obtain ⟨x, y, h⟩ := G.exists_isLink_of_mem_edgeSet (mem_innerEdges.1 he).1
    exact ⟨⟨x, h.left_mem⟩, ⟨y, h.right_mem⟩, h⟩
  have : Nonempty V(G) := ⟨⟨a, hS ha⟩⟩
  choose! ex ey hxy using hends
  have hxS : ∀ e ∈ innerEdges G S, (ex e : α) ∈ S := fun e he =>
    (mem_innerEdges.1 he).2 _ (hxy e he).inc_left
  have hyS : ∀ e ∈ innerEdges G S, (ey e : α) ∈ S := fun e he =>
    (mem_innerEdges.1 he).2 _ (hxy e he).inc_right
  -- no inner edge is a loop: a loop on `S` is an elementary cycle on `S`
  have hnl : ∀ e ∈ innerEdges G S, ex e ≠ ey e := by
    intro e he heq
    apply hno
    have hl : G.IsLink e (ex e) (ex e) := by
      have h := hxy e he
      rwa [← heq] at h
    exact hasCycleOn_of_loop hl (hxS e he)
  let d : {x : V(G) | (x : α) ∈ S} := ⟨⟨a, hS ha⟩, ha⟩
  let toT : V(G) → {x : V(G) | (x : α) ∈ S} :=
    fun z => if h : (z : α) ∈ S then ⟨z, h⟩ else d
  have toT_val : ∀ z : V(G), (z : α) ∈ S →
      ((toT z : {x : V(G) | (x : α) ∈ S}) : V(G)) = z := by
    intro z hz
    simp only [toT, dite_eq_left hz]
  have hadj : ∀ e ∈ innerEdges G S,
      (G.toSimpleGraph.induce {x : V(G) | (x : α) ∈ S}).Adj (toT (ex e)) (toT (ey e)) := by
    intro e he
    show G.toSimpleGraph.Adj ((toT (ex e) : {x : V(G) | (x : α) ∈ S}) : V(G))
      ((toT (ey e) : {x : V(G) | (x : α) ∈ S}) : V(G))
    rw [toT_val _ (hxS e he), toT_val _ (hyS e he)]
    exact ⟨hnl e he, ⟨e, hxy e he⟩⟩
  let f : β → Sym2 {x : V(G) | (x : α) ∈ S} := fun e => s(toT (ex e), toT (ey e))
  have hf : ∀ e ∈ innerEdges G S,
      f e ∈ (G.toSimpleGraph.induce {x : V(G) | (x : α) ∈ S}).edgeSet :=
    fun e he => (SimpleGraph.mem_edgeSet _).2 (hadj e he)
  have hinj : Set.InjOn f (innerEdges G S) := by
    intro e he e' he' hf'
    by_contra hne'
    have h1 := congrArg (Sym2.map (Subtype.val : {x : V(G) | (x : α) ∈ S} → V(G))) hf'
    simp only [f, Sym2.map_mk, toT_val _ (hxS e he), toT_val _ (hyS e he),
      toT_val _ (hxS e' he'), toT_val _ (hyS e' he')] at h1
    have h2 : s((ex e' : α), (ey e' : α)) = s((ex e : α), (ey e : α)) := by
      have h3 := congrArg (Sym2.map (Subtype.val : V(G) → α)) h1
      simp only [Sym2.map_mk] at h3
      exact h3.symm
    have hlink' : G.IsLink e' (ex e) (ey e) := (hxy e' he').isLink_iff_sym2_eq.2 h2
    exact hno (hasCycleOn_of_digon (hxy e he) hlink' hne'
      (fun h => hnl e he (Subtype.ext h))
      (hxS e he) (hyS e he))
  have hle := Set.ncard_le_ncard_of_injOn f hf hinj (Set.toFinite _)
  have hNat : Nat.card (G.toSimpleGraph.induce {x : V(G) | (x : α) ∈ S}).edgeSet =
      (G.toSimpleGraph.induce {x : V(G) | (x : α) ∈ S}).edgeSet.ncard :=
    Nat.card_coe_set_eq _
  omega

/-- A finite nonempty shore of a cubic multigraph with at most one boundary edge contains an
elementary cycle (CCI `hasCycleOn_of_cubic_small_boundary`, batch 2 item B4). The handshake gives
`3|S| = 2|inner S| + |δ S| ≤ 2|inner S| + 1`, so `|S| ≤ |inner S|` (as `|S| ≥ 1`). -/
theorem hasCycleOn_of_cubic_small_boundary {G : Graph α β} (hE : E(G).Finite) (hV : V(G).Finite)
    (hC : ∀ v ∈ V(G), G.degree v = 3) {S : Set α} (hS : S ⊆ V(G)) (hne : S.Nonempty)
    (hb : (G.edgeBoundary S).ncard ≤ 1) : G.HasCycleOn S := by
  have hSf : S.Finite := hV.subset hS
  have h3 : ∀ x ∈ hSf.toFinset, G.degree x = 3 := fun x hx =>
    hC x (hS (hSf.mem_toFinset.1 hx))
  have hdeg : (∑ x ∈ hSf.toFinset, G.degree x) = 3 * S.ncard := by
    rw [Finset.sum_congr rfl h3, Finset.sum_const, smul_eq_mul,
      Set.ncard_eq_toFinset_card S hSf, mul_comm]
  have hsum := sum_degree_eq_inner_add_boundary G hE hSf
  have hpos : 0 < S.ncard := (Set.ncard_pos hSf).mpr hne
  have hcard : S.ncard ≤ (innerEdges G S).ncard := by omega
  exact hasCycleOn_of_card_le_innerEdges G hSf hS hne hcard

end Graph
