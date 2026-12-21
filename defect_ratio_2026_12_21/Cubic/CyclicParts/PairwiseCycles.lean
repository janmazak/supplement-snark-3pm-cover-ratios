module
public import Cubic.CyclicParts.ShortestCycleCut

@[expose] public section

/-!
# Cubic graphs whose cycles pairwise meet

Task F2 of the Nedela-Skoviera Theorem 17 route (simple-graph case of the classification used by
paper Theorem 7). A finite simple cubic graph in which any two cycles share a vertex is isomorphic
to `K4` or to `K3,3`. The multigraph exception `Theta2` is not covered here.

* `exists_isShortestCycle`: a cubic graph with a vertex has a shortest cycle.
* `false_of_isCyclicCut_of_pairwise`: under the pairwise-meeting hypothesis there is no
  cycle-separating edge cut (both shores would carry vertex-disjoint cycles).
* `nonempty_iso_top_four`, `nonempty_iso_completeBipartite_three`: the two exceptional orders
  (`(4,3)` and `(6,4)` of `exists_isCyclicCut_card_of_isShortestCycle`) are K4 and K3,3.
* `isK4_or_K33_of_pairwise_meet`: the classification.
-/

namespace SimpleGraph

open Finset

variable {V : Type*} [Fintype V] [DecidableEq V]

omit [Fintype V] [DecidableEq V] in
/-- A cycle inside a cyclic shore: some cycle of `G` has its support inside `X`. -/
theorem exists_cycle_subset_of_cyclicShore {G : SimpleGraph V} {X : Finset V}
    (h : cyclicShore G X) :
    ∃ (u : V) (d : G.Walk u u), d.IsCycle ∧ ∀ z ∈ d.support, z ∈ X := by
  unfold cyclicShore at h
  have hex : ∃ (u : (X : Set V)) (d : (G.induce (X : Set V)).Walk u u), d.IsCycle := by
    by_contra hcon
    apply h
    intro u d hd
    exact hcon ⟨u, d, hd⟩
  obtain ⟨u, d, hd⟩ := hex
  have hinj : Function.Injective (indHom (G := G) (X : Set V)) :=
    fun a b hab => Subtype.val_injective hab
  have hm : (d.map (indHom (X : Set V))).IsCycle :=
    (Walk.isCycle_map_iff_of_injective hinj).mpr hd
  refine ⟨_, d.map (indHom (X : Set V)), hm, ?_⟩
  intro z hz
  rw [Walk.support_map, List.mem_map] at hz
  obtain ⟨a, -, rfl⟩ := hz
  exact Finset.mem_coe.mp a.2

/-- Under the pairwise-meeting hypothesis, no edge cut has cycles on both sides. -/
theorem false_of_isCyclicCut_of_pairwise {G : SimpleGraph V}
    (hcyc : ∀ {u v : V} (p : G.Walk u u) (q : G.Walk v v), p.IsCycle → q.IsCycle →
      ∃ w, w ∈ p.support ∧ w ∈ q.support)
    {X : Finset V} (hX : IsCyclicCut G X) : False := by
  obtain ⟨-, -, h1, h2⟩ := hX
  obtain ⟨u, d, hd, hdX⟩ := exists_cycle_subset_of_cyclicShore h1
  obtain ⟨u', d', hd', hdX'⟩ := exists_cycle_subset_of_cyclicShore h2
  obtain ⟨w, hw1, hw2⟩ := hcyc d d' hd hd'
  have ha := hdX w hw1
  have hb := hdX' w hw2
  rw [Finset.mem_sdiff] at hb
  exact hb.2 ha

/-- A cubic graph with a vertex has a shortest cycle. -/
theorem exists_isShortestCycle [Nonempty V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hC : IsCubic G) : ∃ (v : V) (c : G.Walk v v), IsShortestCycle c := by
  classical
  obtain ⟨v0⟩ := ‹Nonempty V›
  have hcyc : ∃ (u : V) (d : G.Walk u u), d.IsCycle := by
    by_contra hcon
    have hac : G.IsAcyclic := fun u d hd => hcon ⟨u, d, hd⟩
    have hF := card_edgeBoundary_eq_card_add_two_mul_card_connectedComponent G hC
      (univ : Finset V) (hac.induce _)
    have hb : edgeBoundary G (univ : Finset V) = ∅ := by
      ext e
      simp [edgeBoundary]
    rw [hb, card_empty] at hF
    have : Nonempty (G.induce ((univ : Finset V) : Set V)).ConnectedComponent :=
      ⟨(G.induce ((univ : Finset V) : Set V)).connectedComponentMk ⟨v0, by simp⟩⟩
    have hpos : 0 < Nat.card (G.induce ((univ : Finset V) : Set V)).ConnectedComponent :=
      Nat.card_pos
    have hpos2 : 0 < (univ : Finset V).card := card_pos.mpr univ_nonempty
    omega
  have hex : ∃ n, ∃ (v : V) (c : G.Walk v v), c.IsCycle ∧ c.length = n := by
    obtain ⟨u, d, hd⟩ := hcyc
    exact ⟨d.length, u, d, hd, rfl⟩
  obtain ⟨v, c, hc, hlen⟩ := Nat.find_spec hex
  refine ⟨v, c, hc, fun {w} d hd => ?_⟩
  rw [hlen]
  exact Nat.find_min' hex ⟨w, d, hd, rfl⟩

omit [Fintype V] [DecidableEq V] in
/-- A triangle is a cycle. -/
theorem isCycle_triangle {G : SimpleGraph V} {a b c : V} (hab : G.Adj a b) (hbc : G.Adj b c)
    (hca : G.Adj c a) : (Walk.cons hab (Walk.cons hbc (Walk.cons hca Walk.nil))).IsCycle := by
  have h1 := hab.ne
  have h2 := hbc.ne
  have h3 := hca.ne
  rw [Walk.cons_isCycle_iff]
  simp [Walk.isPath_def, h1, h2, h3, h1.symm, h3.symm]

omit [Fintype V] [DecidableEq V] in
/-- Girth at least four: no triangle. -/
theorem not_triangle_of_isShortestCycle {G : SimpleGraph V} {v : V} {c : G.Walk v v}
    (hc : IsShortestCycle c) (h4 : 4 ≤ c.length) {a b d : V} (hab : G.Adj a b)
    (hbd : G.Adj b d) (hda : G.Adj d a) : False := by
  have h3 := hc.2 _ (isCycle_triangle hab hbd hda)
  simp only [Walk.length_cons, Walk.length_nil] at h3
  omega

omit [DecidableEq V] in
/-- If the neighbourhood of `x` lies in a 3-set `t`, then it equals `t`. -/
theorem adj_iff_mem_of_subset {G : SimpleGraph V} [DecidableRel G.Adj] (hC : IsCubic G)
    {x : V} {t : Finset V} (ht : t.card = 3) (h : ∀ y, G.Adj x y → y ∈ t) (y : V) :
    G.Adj x y ↔ y ∈ t := by
  have hsub : G.neighborFinset x ⊆ t := fun z hz => h z ((G.mem_neighborFinset _ _).mp hz)
  have hcard : t.card ≤ (G.neighborFinset x).card := by
    rw [card_neighborFinset_eq_degree, hC x, ht]
  have heq := eq_of_subset_of_card_le hsub hcard
  constructor
  · intro hxy
    exact h y hxy
  · intro hy
    have : y ∈ G.neighborFinset x := by rw [heq]; exact hy
    exact (G.mem_neighborFinset _ _).mp this

omit [DecidableEq V] in
/-- If a 3-set `t` lies in the neighbourhood of `x`, then the neighbourhood equals `t`. -/
theorem adj_iff_mem_of_superset {G : SimpleGraph V} [DecidableRel G.Adj] (hC : IsCubic G)
    {x : V} {t : Finset V} (ht : t.card = 3) (h : ∀ y ∈ t, G.Adj x y) (y : V) :
    G.Adj x y ↔ y ∈ t := by
  have hsub : t ⊆ G.neighborFinset x := fun z hz => (G.mem_neighborFinset _ _).mpr (h z hz)
  have hcard : (G.neighborFinset x).card ≤ t.card := by
    rw [card_neighborFinset_eq_degree, hC x, ht]
  have heq := eq_of_subset_of_card_le hsub hcard
  constructor
  · intro hxy
    have : y ∈ G.neighborFinset x := (G.mem_neighborFinset _ _).mpr hxy
    rw [← heq] at this
    exact this
  · intro hy
    exact h y hy

/-- A cubic graph on four vertices is complete. -/
theorem adj_of_card_four {G : SimpleGraph V} [DecidableRel G.Adj] (hC : IsCubic G)
    (hn : Fintype.card V = 4) {x y : V} (hxy : x ≠ y) : G.Adj x y := by
  have hsub : G.neighborFinset x ⊆ univ.erase x := by
    intro z hz
    have hadj := (G.mem_neighborFinset _ _).mp hz
    exact mem_erase.mpr ⟨(G.ne_of_adj hadj).symm, mem_univ _⟩
  have hcard : (univ.erase x).card = 3 := by
    rw [card_erase_of_mem (mem_univ _), card_univ, hn]
  have hle : (univ.erase x).card ≤ (G.neighborFinset x).card := by
    rw [hcard, card_neighborFinset_eq_degree, hC x]
  have heq := eq_of_subset_of_card_le hsub hle
  have : y ∈ G.neighborFinset x := by
    rw [heq]
    exact mem_erase.mpr ⟨hxy.symm, mem_univ _⟩
  exact (G.mem_neighborFinset _ _).mp this

/-- A cubic graph on four vertices is K4. -/
theorem nonempty_iso_top_four {G : SimpleGraph V} [DecidableRel G.Adj] (hC : IsCubic G)
    (hn : Fintype.card V = 4) : Nonempty (G ≃g (⊤ : SimpleGraph (Fin 4))) := by
  let e : V ≃ Fin 4 := Fintype.equivFinOfCardEq hn
  refine ⟨{ toEquiv := e, map_rel_iff' := ?_ }⟩
  intro x y
  rw [top_adj, e.injective.ne_iff]
  constructor
  · intro h
    exact adj_of_card_four hC hn h
  · intro h
    exact G.ne_of_adj h


/-- A cubic graph on six vertices with no triangle is K3,3. The vertex `v` has neighbours `a, b, c`
(pairwise non-adjacent); the other two vertices `d, e` are adjacent to all of `a, b, c`. -/
theorem nonempty_iso_completeBipartite_three {G : SimpleGraph V} [DecidableRel G.Adj]
    (hC : IsCubic G) (hn : Fintype.card V = 6)
    (htri : ∀ a b d : V, G.Adj a b → G.Adj b d → G.Adj d a → False) :
    Nonempty (G ≃g completeBipartiteGraph (Fin 3) (Fin 3)) := by
  classical
  obtain ⟨v⟩ : Nonempty V := Fintype.card_pos_iff.mp (by omega)
  have hdeg3 : (G.neighborFinset v).card = 3 := by rw [card_neighborFinset_eq_degree, hC v]
  obtain ⟨a, b, c, hab, hac, hbc, hN⟩ := card_eq_three.mp hdeg3
  have hvN : ∀ y, G.Adj v y ↔ y ∈ ({a, b, c} : Finset V) := fun y => by
    rw [← hN, G.mem_neighborFinset]
  have hva : G.Adj v a := (hvN a).mpr (by simp)
  have hvb : G.Adj v b := (hvN b).mpr (by simp)
  have hvc : G.Adj v c := (hvN c).mpr (by simp)
  have nab : ¬ G.Adj a b := fun h => htri v a b hva h hvb.symm
  have nac : ¬ G.Adj a c := fun h => htri v a c hva h hvc.symm
  have nbc : ¬ G.Adj b c := fun h => htri v b c hvb h hvc.symm
  have hvab : v ≠ a := hva.ne
  have hvbb : v ≠ b := hvb.ne
  have hvcc : v ≠ c := hvc.ne
  have h4 : ({v, a, b, c} : Finset V).card = 4 := by
    have hv' : v ∉ ({a, b, c} : Finset V) := by simp [hvab, hvbb, hvcc]
    have ha' : a ∉ ({b, c} : Finset V) := by simp [hab, hac]
    rw [card_insert_of_notMem hv', card_insert_of_notMem ha', card_pair hbc]
  have hT : ({v, a, b, c} : Finset V)ᶜ.card = 2 := by rw [card_compl, hn, h4]
  obtain ⟨d, e, hde, hD⟩ := card_eq_two.mp hT
  have hmemD : ∀ y, y ∉ ({v, a, b, c} : Finset V) → y = d ∨ y = e := by
    intro y hy
    have : y ∈ ({v, a, b, c} : Finset V)ᶜ := mem_compl.mpr hy
    rw [hD] at this
    simpa using this
  have hdC : d ∈ ({v, a, b, c} : Finset V)ᶜ := by rw [hD]; simp
  have heC : e ∈ ({v, a, b, c} : Finset V)ᶜ := by rw [hD]; simp
  obtain ⟨hdv, hda, hdb, hdc⟩ : d ≠ v ∧ d ≠ a ∧ d ≠ b ∧ d ≠ c := by simpa using hdC
  obtain ⟨hev, hea, heb, hec⟩ : e ≠ v ∧ e ≠ a ∧ e ≠ b ∧ e ≠ c := by simpa using heC
  have hall : ∀ y, y = v ∨ y = a ∨ y = b ∨ y = c ∨ y = d ∨ y = e := by
    intro y
    by_cases h1 : y = v
    · exact Or.inl h1
    by_cases h2 : y = a
    · exact Or.inr (Or.inl h2)
    by_cases h3 : y = b
    · exact Or.inr (Or.inr (Or.inl h3))
    by_cases h4' : y = c
    · exact Or.inr (Or.inr (Or.inr (Or.inl h4')))
    rcases hmemD y (by simp [h1, h2, h3, h4']) with h | h
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h))))
  have hvd : v ≠ d := hdv.symm
  have hve : v ≠ e := hev.symm
  have hLcard : ({v, d, e} : Finset V).card = 3 := card_eq_three.mpr ⟨v, d, e, hvd, hve, hde, rfl⟩
  have hRcard : ({a, b, c} : Finset V).card = 3 := card_eq_three.mpr ⟨a, b, c, hab, hac, hbc, rfl⟩
  -- neighbourhoods of a, b, c lie in L = {v, d, e}
  have hA : ∀ y, G.Adj a y ↔ y ∈ ({v, d, e} : Finset V) := by
    refine adj_iff_mem_of_subset hC hLcard ?_
    intro y hy
    rcases hall y with h | h | h | h | h | h
    · rw [h]; simp
    · rw [h] at hy; exact (G.irrefl hy).elim
    · rw [h] at hy; exact (nab hy).elim
    · rw [h] at hy; exact (nac hy).elim
    · rw [h]; simp
    · rw [h]; simp
  have hB : ∀ y, G.Adj b y ↔ y ∈ ({v, d, e} : Finset V) := by
    refine adj_iff_mem_of_subset hC hLcard ?_
    intro y hy
    rcases hall y with h | h | h | h | h | h
    · rw [h]; simp
    · rw [h] at hy; exact (nab hy.symm).elim
    · rw [h] at hy; exact (G.irrefl hy).elim
    · rw [h] at hy; exact (nbc hy).elim
    · rw [h]; simp
    · rw [h]; simp
  have hC' : ∀ y, G.Adj c y ↔ y ∈ ({v, d, e} : Finset V) := by
    refine adj_iff_mem_of_subset hC hLcard ?_
    intro y hy
    rcases hall y with h | h | h | h | h | h
    · rw [h]; simp
    · rw [h] at hy; exact (nac hy.symm).elim
    · rw [h] at hy; exact (nbc hy.symm).elim
    · rw [h] at hy; exact (G.irrefl hy).elim
    · rw [h]; simp
    · rw [h]; simp
  -- d and e are adjacent to a, b, c
  have hD' : ∀ y, G.Adj d y ↔ y ∈ ({a, b, c} : Finset V) := by
    refine adj_iff_mem_of_superset hC hRcard ?_
    intro y hy
    simp only [mem_insert, mem_singleton] at hy
    rcases hy with h | h | h
    · rw [h]; exact ((hA d).mpr (by simp)).symm
    · rw [h]; exact ((hB d).mpr (by simp)).symm
    · rw [h]; exact ((hC' d).mpr (by simp)).symm
  have hE' : ∀ y, G.Adj e y ↔ y ∈ ({a, b, c} : Finset V) := by
    refine adj_iff_mem_of_superset hC hRcard ?_
    intro y hy
    simp only [mem_insert, mem_singleton] at hy
    rcases hy with h | h | h
    · rw [h]; exact ((hA e).mpr (by simp)).symm
    · rw [h]; exact ((hB e).mpr (by simp)).symm
    · rw [h]; exact ((hC' e).mpr (by simp)).symm
  -- the bipartition L = {v, d, e} versus R = {a, b, c}
  have hK1 : ∀ x y, x ∈ ({v, d, e} : Finset V) → (G.Adj x y ↔ y ∈ ({a, b, c} : Finset V)) := by
    intro x y hx
    simp only [mem_insert, mem_singleton] at hx
    rcases hx with h | h | h
    · rw [h]; exact hvN y
    · rw [h]; exact hD' y
    · rw [h]; exact hE' y
  have hK2 : ∀ x y, x ∈ ({a, b, c} : Finset V) → (G.Adj x y ↔ y ∈ ({v, d, e} : Finset V)) := by
    intro x y hx
    simp only [mem_insert, mem_singleton] at hx
    rcases hx with h | h | h
    · rw [h]; exact hA y
    · rw [h]; exact hB y
    · rw [h]; exact hC' y
  have hLR : ∀ x, x ∈ ({v, d, e} : Finset V) → x ∉ ({a, b, c} : Finset V) := by
    intro x hx hx'
    simp only [mem_insert, mem_singleton] at hx hx'
    rcases hx with h | h | h <;> rw [h] at hx' <;>
      simp [hvab, hvbb, hvcc, hda, hdb, hdc, hea, heb, hec] at hx'
  have hRiff : ∀ x, x ∈ ({a, b, c} : Finset V) ↔ x ∉ ({v, d, e} : Finset V) := by
    intro x
    constructor
    · intro hx hL
      exact hLR x hL hx
    · intro hnL
      rcases hall x with h | h | h | h | h | h
      · exact absurd (by simp [h]) hnL
      · rw [h]; simp
      · rw [h]; simp
      · rw [h]; simp
      · exact absurd (by simp [h]) hnL
      · exact absurd (by simp [h]) hnL
  have hK : ∀ x y, G.Adj x y ↔
      ((x ∈ ({v, d, e} : Finset V) ∧ y ∈ ({a, b, c} : Finset V)) ∨
        (x ∈ ({a, b, c} : Finset V) ∧ y ∈ ({v, d, e} : Finset V))) := by
    intro x y
    by_cases hx : x ∈ ({v, d, e} : Finset V)
    · have hxR : x ∉ ({a, b, c} : Finset V) := hLR x hx
      constructor
      · intro h
        exact Or.inl ⟨hx, (hK1 x y hx).mp h⟩
      · rintro (⟨-, h⟩ | ⟨h, -⟩)
        · exact (hK1 x y hx).mpr h
        · exact (hxR h).elim
    · have hxR : x ∈ ({a, b, c} : Finset V) := (hRiff x).mpr hx
      constructor
      · intro h
        exact Or.inr ⟨hxR, (hK2 x y hxR).mp h⟩
      · rintro (⟨h, -⟩ | ⟨-, h⟩)
        · exact (hx h).elim
        · exact (hK2 x y hxR).mpr h
  -- the sides of the bipartition, as subtypes
  let p : V → Prop := fun x => x ∈ ({v, d, e} : Finset V)
  let E : V ≃ {x // p x} ⊕ {x // ¬ p x} := (Equiv.sumCompl p).symm
  have hEadj : ∀ x y, (completeBipartiteGraph {x // p x} {x // ¬ p x}).Adj (E x) (E y) ↔
      ((x ∈ ({v, d, e} : Finset V) ∧ y ∉ ({v, d, e} : Finset V)) ∨
        (x ∉ ({v, d, e} : Finset V) ∧ y ∈ ({v, d, e} : Finset V))) := by
    intro x y
    by_cases hx : x ∈ ({v, d, e} : Finset V) <;> by_cases hy : y ∈ ({v, d, e} : Finset V)
    · simp [E, p, hx, hy, completeBipartiteGraph]
    · simp [E, p, hx, hy, completeBipartiteGraph]
    · simp [E, p, hx, hy, completeBipartiteGraph]
    · simp [E, p, hx, hy, completeBipartiteGraph]
  have hφ : G ≃g completeBipartiteGraph {x // p x} {x // ¬ p x} :=
    { toEquiv := E
      map_rel_iff' := by
        intro x y
        rw [hEadj x y, hK x y]
        simp only [hRiff] }
  have hcL : Fintype.card {x // p x} = 3 := by
    rw [Fintype.card_subtype, ← hLcard]
    congr 1
    ext x
    simp [p]
  have hcR : Fintype.card {x // ¬ p x} = 3 := by
    rw [Fintype.card_subtype, ← hRcard]
    congr 1
    ext x
    simp only [mem_filter, mem_univ, true_and, p, hRiff]
  exact ⟨hφ.trans (completeBipartiteGraphCongr (Fintype.equivFinOfCardEq hcL)
    (Fintype.equivFinOfCardEq hcR))⟩

/-- Paper Proposition 1 in the simple cubic case, under the pairwise-meeting hypothesis: a finite
simple cubic graph in which any two cycles share a vertex is K4 or K3,3. -/
theorem isK4_or_K33_of_pairwise_meet {G : SimpleGraph V} [DecidableRel G.Adj] [Nonempty V]
    (hC : IsCubic G)
    (hcyc : ∀ {u v : V} (p : G.Walk u u) (q : G.Walk v v), p.IsCycle → q.IsCycle →
      ∃ w, w ∈ p.support ∧ w ∈ q.support) :
    Nonempty (G ≃g (⊤ : SimpleGraph (Fin 4))) ∨
      Nonempty (G ≃g completeBipartiteGraph (Fin 3) (Fin 3)) := by
  obtain ⟨v, c, hc⟩ := exists_isShortestCycle hC
  rcases exists_isCyclicCut_card_of_isShortestCycle hC hc with ⟨X, hX, -⟩ | ⟨hn, -⟩ | ⟨hn, hl⟩
  · exact (false_of_isCyclicCut_of_pairwise hcyc hX).elim
  · exact Or.inl (nonempty_iso_top_four hC hn)
  · refine Or.inr (nonempty_iso_completeBipartite_three hC hn ?_)
    intro a b d hab hbd hda
    exact not_triangle_of_isShortestCycle hc (by omega) hab hbd hda

end SimpleGraph
