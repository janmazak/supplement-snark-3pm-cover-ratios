module
public import Cubic.Multigraph.ForestBoundary
public import Mathlib.Data.Fin.VecNotation
public import Cubic.Multigraph.SimpleView
public import Cubic.CyclicParts.PairwiseCycles
@[expose] public section

/-!
# Cubic multigraphs whose cycles pairwise meet: loops and parallel edges

Let `G` be a finite cubic multigraph (loops and parallel edges allowed) in which any two
elementary cycles share a vertex. This file proves the two multigraph reductions behind the
classification of such graphs (`K4`, `K3,3` or `Θ2`):

* `Graph.not_isLink_self_of_pairwise_meet`: `G` has no loop;
* `Graph.vertexSet_subset_pair_of_parallel_of_pairwise_meet`: two distinct parallel edges between
  `x ≠ y` leave no vertex outside `{x, y}`, so `G` is the three-edge `Θ2`-shape on `{x, y}`.

Both are cut arguments. A finite vertex set `X` with no elementary cycle inside it has
`|X| + 2 ≤ |δX|` (`Graph.card_add_two_le_edgeBoundary`). The loop or digon supplies a cycle on
its own vertices, so the complement `V \ {x}` or `V \ {x, y}` must carry a cycle if it is large
enough, and pairwise meeting is then violated.
-/

open Classical

namespace Graph

universe u v

variable {α : Type u} {β : Type v} (G : Graph α β)

/-- Pairwise meeting of cycles, in the library's cycle notion, lifted to vertex shores. -/
theorem exists_mem_mem_of_hasCycleOn {S T : Set α}
    (hmeet : ∀ C D : Graph.Walk.Cycle (G := G), ∃ x, x ∈ C.vertexSupport ∧ x ∈ D.vertexSupport)
    (hS : G.HasCycleOn S) (hT : G.HasCycleOn T) : ∃ x, x ∈ S ∧ x ∈ T := by
  obtain ⟨C, hC⟩ := hS
  obtain ⟨D, hD⟩ := hT
  obtain ⟨x, hx1, hx2⟩ := hmeet C D
  exact ⟨x, hC hx1, hD hx2⟩

/-- In a finite cubic multigraph with pairwise meeting cycles there is no loop. -/
theorem not_isLink_self_of_pairwise_meet (hV : V(G).Finite) (hE : E(G).Finite)
    (hcub : ∀ x ∈ V(G), G.degree x = 3)
    (hmeet : ∀ C D : Graph.Walk.Cycle (G := G), ∃ x, x ∈ C.vertexSupport ∧ x ∈ D.vertexSupport)
    {e : β} {v : α} (hl : G.IsLink e v v) : False := by
  have hvV : v ∈ V(G) := hl.left_mem
  have hS : G.HasCycleOn {v} := hasCycleOn_singleton_of_isLoop G hl
  have hsum := sum_degree_eq_two_mul_inner_add_boundary G hE (Set.finite_singleton v)
  have hfin : (Set.finite_singleton v).toFinset = {v} := by ext; simp
  rw [hfin, Finset.sum_singleton, hcub v hvV] at hsum
  have hinner : 1 ≤ (G.innerEdges {v}).ncard := by
    have he : e ∈ G.innerEdges {v} := ⟨v, rfl, v, rfl, hl⟩
    exact (Set.ncard_pos (hE.subset (innerEdges_subset G _))).2 ⟨e, he⟩
  have hbd : (G.edgeBoundary {v}).ncard = 1 := by omega
  obtain ⟨f, x, hxv, y, hyv, hfl⟩ := Set.nonempty_of_ncard_ne_zero (by omega : (G.edgeBoundary {v}).ncard ≠ 0)
  have hyne : y ≠ v := fun h => hyv (by simp [h])
  have hXne : (V(G) \ {v}).Nonempty := ⟨y, hfl.right_mem, by simpa using hyne⟩
  have hXV : V(G) \ {v} ⊆ V(G) := Set.sdiff_subset
  have hXf : (V(G) \ {v}).Finite := hV.subset hXV
  have hC : ∀ z ∈ V(G) \ {v}, G.degree z = 3 := fun z hz => hcub z hz.1
  have hX : G.HasCycleOn (V(G) \ {v}) := by
    by_contra hnc
    have h := card_add_two_le_edgeBoundary G hE hXV hXf hXne hC hnc
    rw [edgeBoundary_vertexSet_diff G {v}, hbd] at h
    omega
  obtain ⟨w, hw1, hw2⟩ := exists_mem_mem_of_hasCycleOn G hmeet hS hX
  exact hw2.2 hw1

/-- Two distinct parallel edges between distinct vertices `x`, `y` of a finite cubic multigraph
with pairwise meeting cycles exhaust the vertex set: `V(G) ⊆ {x, y}`. -/
theorem mem_pair_of_parallel_of_pairwise_meet (hV : V(G).Finite) (hE : E(G).Finite)
    (hcub : ∀ x ∈ V(G), G.degree x = 3)
    (hmeet : ∀ C D : Graph.Walk.Cycle (G := G), ∃ x, x ∈ C.vertexSupport ∧ x ∈ D.vertexSupport)
    {e f : β} {x y : α} (he : G.IsLink e x y) (hf : G.IsLink f x y)
    (hef : e ≠ f) (hxy : x ≠ y) : ∀ z ∈ V(G), z = x ∨ z = y := by
  intro z hz
  by_contra hzxy
  have hzx : z ∉ ({x, y} : Set α) := by simpa using hzxy
  have hxV : x ∈ V(G) := he.left_mem
  have hyV : y ∈ V(G) := he.right_mem
  have hS : G.HasCycleOn {x, y} := hasCycleOn_pair_of_parallel G he hf hef hxy
  have hsum := sum_degree_eq_two_mul_inner_add_boundary G hE (Set.toFinite ({x, y} : Set α))
  have hfin : (Set.toFinite ({x, y} : Set α)).toFinset = {x, y} := by ext; simp
  rw [hfin, Finset.sum_pair hxy, hcub x hxV, hcub y hyV] at hsum
  have hpair : ({e, f} : Set β) ⊆ G.innerEdges {x, y} := by
    intro g hg
    rcases hg with rfl | rfl
    · exact ⟨x, by simp, y, by simp, he⟩
    · exact ⟨x, by simp, y, by simp, hf⟩
  have hinner : 2 ≤ (G.innerEdges {x, y}).ncard := by
    have h := Set.ncard_le_ncard hpair (hE.subset (innerEdges_subset G _))
    rwa [Set.ncard_pair hef] at h
  have hXne : (V(G) \ {x, y}).Nonempty := ⟨z, hz, hzx⟩
  have hXV : V(G) \ {x, y} ⊆ V(G) := Set.sdiff_subset
  have hXf : (V(G) \ {x, y}).Finite := hV.subset hXV
  have hC : ∀ w ∈ V(G) \ {x, y}, G.degree w = 3 := fun w hw => hcub w hw.1
  have hX : G.HasCycleOn (V(G) \ {x, y}) := by
    by_contra hnc
    have h := card_add_two_le_edgeBoundary G hE hXV hXf hXne hC hnc
    rw [edgeBoundary_vertexSet_diff G {x, y}] at h
    have hpos : 0 < (V(G) \ {x, y}).ncard := (Set.ncard_pos hXf).2 hXne
    omega
  obtain ⟨w, hw1, hw2⟩ := exists_mem_mem_of_hasCycleOn G hmeet hS hX
  exact hw2.2 hw1

/-- The three-edge shape `Θ2`: two distinct parallel edges between `x ≠ y` in a finite cubic
multigraph with pairwise meeting cycles are the only edges, and `V(G) = {x, y}`. -/
theorem theta2_of_parallel [G.Loopless] (hV : V(G).Finite) (hE : E(G).Finite)
    (hcub : ∀ x ∈ V(G), G.degree x = 3)
    (hmeet : ∀ C D : Graph.Walk.Cycle (G := G), ∃ x, x ∈ C.vertexSupport ∧ x ∈ D.vertexSupport)
    {e f : β} {x y : α} (he : G.IsLink e x y) (hf : G.IsLink f x y)
    (hef : e ≠ f) (hxy : x ≠ y) :
    ∃ (x y : α) (g : Fin 3 → β), x ≠ y ∧ Function.Injective g ∧ (∀ i, G.IsLink (g i) x y) ∧
      V(G) = {x, y} ∧ E(G) = Set.range g := by
  have hV2 := mem_pair_of_parallel_of_pairwise_meet G hV hE hcub hmeet he hf hef hxy
  -- every edge joins x and y
  have hall : ∀ g ∈ E(G), G.IsLink g x y := by
    intro g hg
    obtain ⟨a, b, hl⟩ := exists_isLink_of_mem_edgeSet hg
    have hab := hl.ne
    rcases hV2 a hl.left_mem with ha | ha <;> rcases hV2 b hl.right_mem with hb | hb
    · exact absurd (ha.trans hb.symm) hab
    · rw [ha, hb] at hl; exact hl
    · rw [ha, hb] at hl; exact hl.symm
    · exact absurd (ha.trans hb.symm) hab
  have hinc : ∀ g, G.Inc g x ↔ G.IsLink g x y := by
    intro g
    constructor
    · rintro ⟨z, hz⟩
      rcases hV2 z hz.right_mem with rfl | rfl
      · exact (hz.ne rfl).elim
      · exact hz
    · intro h; exact ⟨y, h⟩
  have hxV : x ∈ V(G) := he.left_mem
  have h3 : Nat.card {g // G.Inc g x} = 3 := by
    rw [← degree_eq_incidence_card G x]; exact hcub x hxV
  have hS : ({g | G.IsLink g x y} : Set β).ncard = 3 := by
    rw [← Nat.card_coe_set_eq, ← h3]
    exact (Nat.card_congr (Equiv.subtypeEquivRight hinc)).symm
  obtain ⟨e1, e2, e3, h12, h13, h23, hS3⟩ := Set.ncard_eq_three.1 hS
  have hmem : ∀ g, g ∈ ({e1, e2, e3} : Set β) ↔ G.IsLink g x y := by
    intro g; rw [← hS3]; rfl
  refine ⟨x, y, ![e1, e2, e3], hxy, ?_, ?_, ?_, ?_⟩
  · intro i j hij
    fin_cases i <;> fin_cases j <;> simp [h12, h13, h23, h12.symm, h13.symm, h23.symm] at hij ⊢
  · intro i
    exact (hmem (![e1, e2, e3] i)).1 (by fin_cases i <;> simp)
  · ext z
    constructor
    · intro hz
      rcases hV2 z hz with h | h <;> simp [h]
    · intro hz
      rcases hz with rfl | rfl
      · exact he.left_mem
      · exact he.right_mem
  · ext g
    constructor
    · intro hg
      have hl := hall g hg
      obtain ⟨i, hi⟩ : ∃ i, (![e1, e2, e3] : Fin 3 → β) i = g := by
        have hm := (hmem g).2 hl
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hm
        rcases hm with rfl | rfl | rfl
        · exact ⟨0, rfl⟩
        · exact ⟨1, rfl⟩
        · exact ⟨2, rfl⟩
      exact ⟨i, hi⟩
    · rintro ⟨i, rfl⟩
      exact ((hmem (![e1, e2, e3] i)).1 (by fin_cases i <;> simp)).edge_mem

/-- Labelling of the edges of a simple multigraph along an enumeration `w` of its vertices.
`R` is the adjacency of the intended model on the index type. -/
theorem exists_edge_labelling [G.Simple] {ι : Type*} (w : ι → α) (hw : Function.Injective w)
    (hV' : V(G) = Set.range w) (R : ι → ι → Prop) (hRs : ∀ i j, R i j → R j i)
    (hR : ∀ i j, G.Adj (w i) (w j) ↔ R i j) [Nonempty β] :
    ∃ e : ι → ι → β, (∀ i j, R i j → G.IsLink (e i j) (w i) (w j)) ∧
      (∀ i j, R i j → e i j = e j i) ∧
      (∀ i j k l, R i j → R k l → e i j = e k l → (i = k ∧ j = l) ∨ (i = l ∧ j = k)) ∧
      E(G) = {g | ∃ i j, R i j ∧ g = e i j} := by
  have key : ∀ i j, R i j → ∃ g, G.IsLink g (w i) (w j) := fun i j h => (hR i j).2 h
  choose! e he using key
  refine ⟨e, he, ?_, ?_, ?_⟩
  · intro i j h
    exact ((he i j h).symm).eq (he j i (hRs i j h))
  · intro i j k l hij hkl h
    have h1 := he i j hij
    have h2 := he k l hkl
    rw [h] at h1
    rcases G.eq_or_eq_of_isLink_of_isLink h1 h2 with hik | hil
    · have h1' : G.IsLink (e k l) (w k) (w j) := by rw [← hik]; exact h1
      have hjl : w j = w l := h2.isLink_iff_eq.1 h1'
      exact Or.inl ⟨hw hik, hw hjl⟩
    · have h1' : G.IsLink (e k l) (w l) (w j) := by rw [← hil]; exact h1
      have hjk : w j = w k := h2.symm.isLink_iff_eq.1 h1'
      exact Or.inr ⟨hw hil, hw hjk⟩
  · ext g
    constructor
    · intro hg
      obtain ⟨a, b, hl⟩ := exists_isLink_of_mem_edgeSet hg
      have ha : a ∈ Set.range w := by rw [← hV']; exact hl.left_mem
      have hb : b ∈ Set.range w := by rw [← hV']; exact hl.right_mem
      obtain ⟨i, rfl⟩ := ha
      obtain ⟨j, rfl⟩ := hb
      have hRij : R i j := (hR i j).1 hl.adj
      exact ⟨i, j, hRij, hl.eq (he i j hRij)⟩
    · rintro ⟨i, j, hRij, rfl⟩
      exact (he i j hRij).edge_mem

/-- Simple case: a finite simple cubic graph with pairwise meeting cycles is `K4` or `K3,3`,
with its vertices and edges listed explicitly. -/
theorem isK4_or_K33_of_simple [G.Simple] (hV : V(G).Finite) (hne : V(G).Nonempty)
    (hcub : ∀ x ∈ V(G), G.degree x = 3)
    (hmeet : ∀ C D : Graph.Walk.Cycle (G := G), ∃ x, x ∈ C.vertexSupport ∧ x ∈ D.vertexSupport) :
    (∃ (v : Fin 4 → α) (e : Fin 4 → Fin 4 → β), Function.Injective v ∧
        (∀ i j, i ≠ j → G.IsLink (e i j) (v i) (v j)) ∧
        (∀ i j k l, i ≠ j → k ≠ l → e i j = e k l → (i = k ∧ j = l) ∨ (i = l ∧ j = k)) ∧
        V(G) = Set.range v ∧ E(G) = {g | ∃ i j, i ≠ j ∧ g = e i j}) ∨
    (∃ (a b : Fin 3 → α) (e : Fin 3 → Fin 3 → β), Function.Injective (Sum.elim a b) ∧
        (∀ i j, G.IsLink (e i j) (a i) (b j)) ∧
        (∀ i j k l, e i j = e k l → i = k ∧ j = l) ∧
        V(G) = Set.range (Sum.elim a b) ∧ E(G) = {g | ∃ i j, g = e i j}) := by
  classical
  have : Fintype V(G) := hV.fintype
  obtain ⟨x0, hx0⟩ := hne
  have : Nonempty β := by
    have h3 := hcub x0 hx0
    rw [degree_eq_incidence_card G x0] at h3
    have hpos : 0 < Nat.card {e : β // G.Inc e x0} := by omega
    obtain ⟨⟨e⟩, -⟩ := Nat.card_pos_iff.1 hpos
    exact ⟨e.1⟩
  have : Nonempty V(G) := ⟨⟨x0, hx0⟩⟩
  let H := G.toSimpleGraph
  have hHc : H.IsRegularOfDegree 3 := fun v =>
    (degree_eq_toSimpleGraph_degree G v).symm.trans (hcub v.1 v.2)
  have hcyc : ∀ {u v : V(G)} (p : H.Walk u u) (q : H.Walk v v), p.IsCycle → q.IsCycle →
      ∃ w, w ∈ p.support ∧ w ∈ q.support := by
    intro u v p q hp hq
    obtain ⟨C, -, -, hCsup⟩ := exists_cycle_of_simpleCycle p hp
    obtain ⟨D, -, -, hDsup⟩ := exists_cycle_of_simpleCycle q hq
    obtain ⟨x, hxC, hxD⟩ := hmeet C D
    have hxC' : x ∈ C.walk.tails := by
      simpa [Graph.Walk.Cycle.vertexSupport_eq_tails] using hxC
    have hxD' : x ∈ D.walk.tails := by
      simpa [Graph.Walk.Cycle.vertexSupport_eq_tails] using hxD
    obtain ⟨w, hw, hwx⟩ := hCsup x hxC'
    obtain ⟨w', hw', hwx'⟩ := hDsup x hxD'
    have hww : w = w' := Subtype.ext (hwx.trans hwx'.symm)
    exact ⟨w, hw, by rw [hww]; exact hw'⟩
  rcases SimpleGraph.isK4_or_K33_of_pairwise_meet (G := H) hHc hcyc with hφ | hφ
  · -- K4
    obtain φ := hφ.some
    let w : Fin 4 → α := fun i => (φ.symm i).1
    have hw : Function.Injective w := fun i j h => φ.symm.injective (Subtype.ext h)
    have hV' : V(G) = Set.range w := by
      ext z
      constructor
      · intro hz
        exact ⟨φ ⟨z, hz⟩, by simp [w]⟩
      · rintro ⟨i, rfl⟩
        exact (φ.symm i).2
    have hR : ∀ i j, G.Adj (w i) (w j) ↔ (⊤ : SimpleGraph (Fin 4)).Adj i j := by
      intro i j
      have h := φ.symm.map_adj_iff (v := i) (w := j)
      rw [← h]
      exact (G.toSimpleGraph_adj_iff (φ.symm i) (φ.symm j)).symm
    obtain ⟨e, he, -, hinj, hE⟩ := exists_edge_labelling G w hw hV' (⊤ : SimpleGraph (Fin 4)).Adj (fun i j h => h.symm) hR
    refine Or.inl ⟨w, e, hw, fun i j hij => he i j ((SimpleGraph.top_adj _ _).2 hij), ?_,
      hV', ?_⟩
    · intro i j k l hij hkl h
      exact hinj i j k l ((SimpleGraph.top_adj _ _).2 hij) ((SimpleGraph.top_adj _ _).2 hkl) h
    · ext g
      rw [hE]
      simp only [Set.mem_ofPred_eq, SimpleGraph.top_adj]
  · -- K3,3
    obtain φ := hφ.some
    let K := completeBipartiteGraph (Fin 3) (Fin 3)
    let w : Fin 3 ⊕ Fin 3 → α := fun p => (φ.symm p).1
    have hw : Function.Injective w := fun i j h => φ.symm.injective (Subtype.ext h)
    have hV' : V(G) = Set.range w := by
      ext z
      constructor
      · intro hz
        exact ⟨φ ⟨z, hz⟩, by simp [w]⟩
      · rintro ⟨i, rfl⟩
        exact (φ.symm i).2
    have hR : ∀ p q, G.Adj (w p) (w q) ↔ K.Adj p q := by
      intro p q
      have h := φ.symm.map_adj_iff (v := p) (w := q)
      rw [← h]
      exact (G.toSimpleGraph_adj_iff (φ.symm p) (φ.symm q)).symm
    obtain ⟨e, he, hsym, hinj, hE⟩ := exists_edge_labelling G w hw hV' K.Adj
      (fun p q h => h.symm) hR
    have hab : Sum.elim (fun i => w (Sum.inl i)) (fun j => w (Sum.inr j)) = w := by
      funext p
      cases p <;> rfl
    refine Or.inr ⟨fun i => w (Sum.inl i), fun j => w (Sum.inr j),
      fun i j => e (Sum.inl i) (Sum.inr j), ?_, ?_, ?_, ?_, ?_⟩
    · rw [hab]; exact hw
    · intro i j
      exact he _ _ (by simp [K, completeBipartiteGraph])
    · intro i j k l h
      rcases hinj _ _ _ _ (by simp [K, completeBipartiteGraph]) (by simp [K, completeBipartiteGraph]) h with h' | h'
      · exact ⟨Sum.inl_injective h'.1, Sum.inr_injective h'.2⟩
      · exact absurd h'.1 (by simp)
    · rw [hV', hab]
    · ext g
      rw [hE]
      simp only [Set.mem_ofPred_eq]
      constructor
      · rintro ⟨p, q, hpq, rfl⟩
        cases p with
        | inl i =>
          cases q with
          | inl k => simp [K, completeBipartiteGraph] at hpq
          | inr j => exact ⟨i, j, rfl⟩
        | inr j =>
          cases q with
          | inl i =>
            exact ⟨i, j, (hsym _ _ hpq.symm).symm⟩
          | inr k => simp [K, completeBipartiteGraph] at hpq
      · rintro ⟨i, j, rfl⟩
        exact ⟨Sum.inl i, Sum.inr j, by simp [K, completeBipartiteGraph], rfl⟩

/-- **Lemma M.** A finite cubic multigraph with nonempty vertex set in which any two cycles share a
vertex is `K4`, `K3,3` or `Θ2`, in explicit labelled form (vertices and edges listed; the three
forms are the cases of the downstream thread counting). Connectedness is not assumed. -/
theorem isK4_or_K33_or_theta2_of_pairwise_meet (hV : V(G).Finite) (hE : E(G).Finite)
    (hne : V(G).Nonempty) (hcub : ∀ x ∈ V(G), G.degree x = 3)
    (hmeet : ∀ C D : Graph.Walk.Cycle (G := G), ∃ x, x ∈ C.vertexSupport ∧ x ∈ D.vertexSupport) :
    (∃ (v : Fin 4 → α) (e : Fin 4 → Fin 4 → β), Function.Injective v ∧
        (∀ i j, i ≠ j → G.IsLink (e i j) (v i) (v j)) ∧
        (∀ i j k l, i ≠ j → k ≠ l → e i j = e k l → (i = k ∧ j = l) ∨ (i = l ∧ j = k)) ∧
        V(G) = Set.range v ∧ E(G) = {g | ∃ i j, i ≠ j ∧ g = e i j}) ∨
    (∃ (a b : Fin 3 → α) (e : Fin 3 → Fin 3 → β), Function.Injective (Sum.elim a b) ∧
        (∀ i j, G.IsLink (e i j) (a i) (b j)) ∧
        (∀ i j k l, e i j = e k l → i = k ∧ j = l) ∧
        V(G) = Set.range (Sum.elim a b) ∧ E(G) = {g | ∃ i j, g = e i j}) ∨
    (∃ (x y : α) (g : Fin 3 → β), x ≠ y ∧ Function.Injective g ∧ (∀ i, G.IsLink (g i) x y) ∧
        V(G) = {x, y} ∧ E(G) = Set.range g) := by
  classical
  have : G.Loopless := ⟨fun e x hl => not_isLink_self_of_pairwise_meet G hV hE hcub hmeet hl⟩
  by_cases hpar : ∃ e f x y, e ≠ f ∧ x ≠ y ∧ G.IsLink e x y ∧ G.IsLink f x y
  · obtain ⟨e, f, x, y, hef, hxy, he, hf⟩ := hpar
    exact Or.inr (Or.inr (theta2_of_parallel G hV hE hcub hmeet he hf hef hxy))
  · have : G.Simple :=
      { eq_of_isLink := fun e f x y he hf => by
          by_contra hef
          exact hpar ⟨e, f, x, y, hef, he.ne, he, hf⟩ }
    rcases isK4_or_K33_of_simple G hV hne hcub hmeet with h | h
    · exact Or.inl h
    · exact Or.inr (Or.inl h)

end Graph
