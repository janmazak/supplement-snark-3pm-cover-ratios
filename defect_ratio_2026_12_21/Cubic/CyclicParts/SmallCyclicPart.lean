module
public import Cubic.CyclicParts.CutCounting
public import Cubic.CyclicParts.CutLemmaM
public import Cubic.CyclicParts.CutInteriorCount
public import Cubic.CyclicParts.CutBranches
public import Cubic.CyclicParts.CutConnected
public import Cubic.CyclicParts.Reduction
public import Cubic.CyclicParts.SmallCyclicPart.K4
public import Cubic.CyclicParts.SmallCyclicPart.K33
public import Cubic.CyclicParts.SmallCyclicPart.Theta2

@[expose] public section

/-!
# Small cyclic parts (Lemma T, task A6.7)

Every minimum cyclic cut shore `D` of boundary size `k` in a cubic graph of girth `g > k` has
`2 * k - 4 < |D|`. This is the `hsmall` hypothesis of `disjoint_of_isAtom_of_small`, so distinct
atoms of boundary size `k < g` are disjoint (`disjoint_of_isAtom_lt_girth`).

Proof, by contradiction with `|D| ≤ 2k - 4`. The boundary is independent (minimum cyclic cuts),
so every vertex of `D` has inner degree `2` or `3` (A6.1). `G[D]` is connected (A6.2), so the
branch set is nonempty and every vertex reaches a branch vertex inside `D` (A6.3). The thread
interior lengths add up to `k` (A6.4), and Lemma M (A6.5) puts the thread multigraph in the K4,
K3,3 or Theta2 case. Each case is closed by its module (`SmallCyclicPart.K4`, `.K33`, `.Theta2`,
A6.6 counting plus the lifted cycles).
-/

namespace SimpleGraph

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

open scoped Graph

/-- Every minimum cyclic cut shore of boundary size `k < g` has more than `2k - 4` vertices
(Lemma T). -/
theorem small_cyclic_part (hC : IsCubic G) {g k : ℕ} (hg : (g : ℕ∞) ≤ G.egirth)
    (hkg : k < g) {D : Finset V} (hD : IsMinimumCyclicCut G D)
    (hk : (edgeBoundary G D).card = k) : 2 * k - 4 < D.card := by
  classical
  by_contra hcon
  have hle : D.card ≤ 2 * k - 4 := not_lt.mp hcon
  have hind := minimum_cyclic_cut_independent G hC D hD
  have hPne : D.Nonempty := hD.1.1
  have hP : ∀ v ∈ D, 2 ≤ innerDeg G D v ∧ innerDeg G D v ≤ 3 := fun v hv =>
    ⟨cut_innerDeg_ge_two G hC hind hv, innerDeg_le_three_of_cubic G hC D v⟩
  have hconnA62 := induce_connected_of_small_cyclic_part G hC hg hkg hle hind hPne
  have hb := branchSet_nonempty G hC hind hk hPne hkg hg hconnA62
  have hconn := exists_walk_to_branch G hb hconnA62
  have : Fintype (Thread G D) := Fintype.ofFinite _
  have hsum_all := sum_thrInner_eq_boundary_card G hC hind hk hconn
  have hsub : branchSet G D ⊆ D := Finset.filter_subset _ _
  have hdiff : D \ branchSet G D = D.filter (fun v => innerDeg G D v = 2) := by
    ext v
    by_cases hvD : v ∈ D
    · by_cases hvB : v ∈ branchSet G D
      · have h3 : innerDeg G D v = 3 := (Finset.mem_filter.mp hvB).2
        simp [Finset.mem_sdiff, Finset.mem_filter, hvD, hvB, h3]
      · have h2 : innerDeg G D v = 2 := innerDeg_eq_two G hP hvD hvB
        simp [Finset.mem_sdiff, Finset.mem_filter, hvD, hvB, h2]
    · simp [Finset.mem_sdiff, Finset.mem_filter, hvD]
  have hPt : D.card = k + (branchSet G D).card := by
    have hcard : (D \ branchSet G D).card = k := by
      rw [hdiff, cut_degree_two_count G hC hind, hk]
    have hsplit := Finset.card_sdiff_add_card_eq_card hsub
    omega
  have hcardlt : D.card < 2 * g := by omega
  have hmeetG : ∀ {u v : V} (c : G.Walk u u) (d : G.Walk v v), c.IsCycle →
      d.IsCycle → (∀ y ∈ c.support, y ∈ D) → (∀ y ∈ d.support, y ∈ D) →
      ∃ y, y ∈ c.support ∧ y ∈ d.support := fun c d hc hd hcD hdD =>
    exists_common_vertex_of_cycles hg hc hd hcD hdD hcardlt
  rcases threadGraph_isK4_or_K33_or_theta2 G hP hb hmeetG with hK4 | hK33 | hTh
  · exact lemmaM_k4_false G hg hkg hP hPt hle hsum_all hK4
  · exact lemmaM_k33_false G hg hkg hP hPt hle hsum_all hK33
  · exact lemmaM_theta2_false G hg hkg hP hPt hle hsum_all hTh

/-- Distinct atoms of boundary size `k < g` are disjoint (task F5). -/
theorem disjoint_of_isAtom_lt_girth (hC : IsCubic G) {g k : ℕ} (hg : (g : ℕ∞) ≤ G.egirth)
    (hkg : k < g) {A B : Finset V} (hA : IsAtom G A) (hB : IsAtom G B)
    (hk : (edgeBoundary G A).card = k) (hAB : A ≠ B) : Disjoint A B :=
  disjoint_of_isAtom_of_small G hC hA hB hk hAB
    (fun _ hD hDk => small_cyclic_part G hC hg hkg hD hDk)

end SimpleGraph
