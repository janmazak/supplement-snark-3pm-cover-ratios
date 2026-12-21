module
public import Cubic.CyclicParts.ShortestCycle
public import Cubic.CyclicParts.ShortestCycleCut
public import Cubic.CyclicParts.VertexTransitiveCc

@[expose] public section

/-!
# Cyclic connectivity of finite simple vertex-transitive cubic graphs: assembly

For a finite simple connected cubic graph `G` of girth `g`, with automorphism group transitive on
vertices, the cyclic edge-connectivity equals `g`, in the form of the paper (Nedela–Škoviera,
Theorem 17):

* `CyclicallyAtLeast G g` (`cyclicallyAtLeast_of_isVertexTransitive`);
* `g ≤ β(G)`, where `β(G) = |E| - |V| + 1` is the cycle rank (`egirth_le_cycleRank`);
* a cycle-separating cut of size `g` exists, or `β(G) = g`: the two exceptions of
  `exists_isCyclicCut_card_of_isShortestCycle` have order `4` (K4) or `6` (K3,3), and then
  `β(G) = g`.

The paper's `cc(G)` is the largest `k ≤ β(G)` such that no cycle-separating set has fewer than `k`
edges. The three conjuncts say that `cc(G) = g`: `k = g` is admissible, and `k = g + 1` is not
(`g + 1 ≤ β` would contradict the cut of size `g` or `β = g`).
-/

namespace SimpleGraph

open Finset

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The cycle rank `β(G) = |E(G)| - |V(G)| + 1` of a finite simple graph, in `ℕ`. For a connected
graph it is the cycle rank; for a cubic graph the subtraction never truncates, since `|E| = 3|V|/2`.

Paper: `cc(G)` is the largest `k ≤ β(G)` such that no cycle-separating set of edges has fewer than
`k` edges. -/
def cycleRank (G : SimpleGraph V) [DecidableRel G.Adj] : ℕ :=
  G.edgeFinset.card + 1 - Fintype.card V

omit [DecidableEq V] in
/-- In a cubic graph, twice the number of edges is three times the number of vertices. -/
theorem two_mul_card_edgeFinset_of_isCubic (G : SimpleGraph V) [DecidableRel G.Adj]
    (hC : IsCubic G) : 2 * G.edgeFinset.card = 3 * Fintype.card V := by
  have hdeg : ∀ v, G.degree v = 3 := hC
  have h := G.sum_degrees_eq_twice_card_edges
  simp only [hdeg, Finset.sum_const, Finset.card_univ, smul_eq_mul] at h
  omega

omit [Fintype V] [DecidableEq V] in
/-- A finite graph of finite girth `g` has a shortest cycle of length `g`. -/
theorem exists_isShortestCycle_of_egirth (G : SimpleGraph V) {g : ℕ} (hg : G.egirth = g) :
    ∃ (a : V) (c : G.Walk a a), IsShortestCycle c ∧ c.length = g := by
  have hcyc : ¬ G.IsAcyclic := fun h => by
    have h' : G.egirth = ⊤ := egirth_eq_top.2 h
    rw [hg] at h'
    exact ENat.natCast_ne_top g h'
  obtain ⟨a, c, hc, hlen⟩ := exists_egirth_eq_length.2 hcyc
  have hl : c.length = g := by exact_mod_cast hlen.symm.trans hg
  refine ⟨a, c, ⟨hc, fun d hd => ?_⟩, hl⟩
  have h1 : G.egirth ≤ d.length := hd.egirth_le_length
  rw [hlen] at h1
  exact_mod_cast h1

/-- Girth versus order for cubic graphs: a finite simple cubic graph of girth `g` has
`g ≤ β(G)`. The proof takes a shortest cycle `c` with vertex set `S`: every vertex of `S` has one
neighbour outside `S`, so `|V| ≥ |S| + 1`; for `g ≥ 5` the outside neighbours are distinct, so
`|V| ≥ 2g`; for `g = 4` the parity of `|V|` (from `2|E| = 3|V|`) gives `|V| ≥ 6`. -/
theorem egirth_le_cycleRank (G : SimpleGraph V) [DecidableRel G.Adj] (hC : IsCubic G) {g : ℕ}
    (hg : G.egirth = g) : g ≤ cycleRank G := by
  classical
  obtain ⟨v, c, hsh, hl⟩ := exists_isShortestCycle_of_egirth G hg
  have h2E := two_mul_card_edgeFinset_of_isCubic G hC
  have hg3 : 3 ≤ c.length := hsh.1.three_le_length
  have hSc : c.support.toFinset.card = c.length := card_support_toFinset_of_isCycle hsh.1
  have hmemS : ∀ u, u ∈ c.support.toFinset ↔ u ∈ c.support := fun u => List.mem_toFinset
  obtain ⟨w0, ⟨hw0S, -⟩, -⟩ := unique_outside_of_isShortestCycle hC hsh c.start_mem_support
  have hpos : 0 < (univ \ c.support.toFinset).card :=
    Finset.card_pos.mpr ⟨w0, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hw0S⟩⟩
  have hcard : (univ \ c.support.toFinset).card + c.support.toFinset.card = Fintype.card V := by
    rw [Finset.card_sdiff_add_card_eq_card (subset_univ _), Finset.card_univ]
  have hn : 2 * g ≤ Fintype.card V + 2 := by
    rcases (show g = 3 ∨ g = 4 ∨ 5 ≤ g by omega) with h | h | h
    · omega
    · omega
    · -- for `g ≥ 5` the outside neighbours of the cycle vertices are distinct
      have hspec : ∀ x ∈ c.support.toFinset, ∃ w, w ∉ c.support.toFinset ∧ G.Adj x w := fun x hx =>
        ((unique_outside_of_isShortestCycle hC hsh ((hmemS x).mp hx)).exists).imp
          fun w hw => ⟨hw.1, hw.2⟩
      choose! f hf using hspec
      have hinj : c.support.toFinset.card ≤ (univ \ c.support.toFinset).card := by
        refine Finset.card_le_card_of_injOn f (fun x hx => ?_) (fun x hx y hy hxy => ?_)
        · exact Finset.mem_coe.mpr
            (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, (hf x (Finset.mem_coe.mp hx)).1⟩)
        · by_contra hne
          have hx' := Finset.mem_coe.mp hx
          have hy' := Finset.mem_coe.mp hy
          have hfx := hf x hx'
          have hfy := hf y hy'
          refine false_of_two_outside_neighbours hsh (by omega) ((hmemS x).mp hx')
            ((hmemS y).mp hy') (w := f x) (fun h => hfx.1 ((hmemS _).mpr h)) hne hfx.2 ?_
          rw [hxy]
          exact hfy.2
      omega
  unfold cycleRank
  omega

/-- Paper form of the vertex-transitive cyclic connectivity theorem. For a finite simple connected
cubic graph `G` of girth `g` whose automorphism group is transitive on vertices:
* every cycle-separating edge cut has at least `g` edges;
* `g ≤ β(G)`, the cycle rank `|E| - |V| + 1`;
* either some cycle-separating cut has exactly `g` edges, or `β(G) = g`.

Together these say `cc(G) = g`. -/
theorem cyclicallyAtLeast_girth_and_cycleRank_of_isVertexTransitive (G : SimpleGraph V)
    [DecidableRel G.Adj] (hC : IsCubic G) (hconn : G.Connected)
    (hvt : ∀ u v : V, ∃ φ : G ≃g G, φ u = v) {g : ℕ} (hg : G.egirth = g) :
    G.CyclicallyAtLeast g ∧ g ≤ cycleRank G ∧
      ((∃ X, IsCyclicCut G X ∧ (edgeBoundary G X).card = g) ∨ cycleRank G = g) := by
  have hlow : G.CyclicallyAtLeast g :=
    cyclicallyAtLeast_of_isVertexTransitive G hC hconn hvt (le_of_eq hg.symm)
  have hβ : g ≤ cycleRank G := egirth_le_cycleRank G hC hg
  obtain ⟨v, c, hsh, hl⟩ := exists_isShortestCycle_of_egirth G hg
  have h2E := two_mul_card_edgeFinset_of_isCubic G hC
  refine ⟨hlow, hβ, ?_⟩
  rcases exists_isCyclicCut_card_of_isShortestCycle hC hsh with ⟨X, hX, hXc⟩ | ⟨h4, h3⟩ | ⟨h6, h4⟩
  · exact Or.inl ⟨X, hX, hXc.trans hl⟩
  · exact Or.inr (by unfold cycleRank; omega)
  · exact Or.inr (by unfold cycleRank; omega)

/-- Paper Proposition 2, upper bound `cc(G) ≤ g` for every finite simple cubic graph `G` of girth
`g`. Since `cc(G)` is the largest `k ≤ β(G)` with `CyclicallyAtLeast G k`, the bound says that
`g + 1` cannot be both `≤ β(G)` and a lower bound on all cycle-separating cut sizes.

The proof uses only `IsCubic` and `egirth = g`: a shortest cycle `c` gives either a cycle-separating
cut of size `g`, which contradicts the lower bound `g + 1`, or one of the two simple exceptions
(K4, K3,3), where `β(G) = g`, contradicting `g + 1 ≤ β(G)`. -/
theorem not_cyclicallyAtLeast_succ_and_cycleRank_of_isCubic (G : SimpleGraph V)
    [DecidableRel G.Adj] (hC : IsCubic G) {g : ℕ} (hg : G.egirth = g) :
    ¬ (G.CyclicallyAtLeast (g + 1) ∧ g + 1 ≤ cycleRank G) := by
  rintro ⟨hlow, hβ⟩
  obtain ⟨v, c, hsh, hl⟩ := exists_isShortestCycle_of_egirth G hg
  have h2E := two_mul_card_edgeFinset_of_isCubic G hC
  rcases exists_isCyclicCut_card_of_isShortestCycle hC hsh with ⟨X, hX, hXc⟩ | ⟨h4, h3⟩ | ⟨h6, h4⟩
  · have h := hlow X hX
    omega
  · unfold cycleRank at hβ
    omega
  · unfold cycleRank at hβ
    omega

/-- Paper upper bound `cc(G) ≤ g` for finite simple connected vertex-transitive cubic graphs of girth
`g`. This is the general bound `not_cyclicallyAtLeast_succ_and_cycleRank_of_isCubic`, which needs
neither connectivity nor vertex-transitivity; the hypotheses are kept, unused, so the statement is unchanged. -/
theorem not_cyclicallyAtLeast_succ_and_cycleRank_of_isVertexTransitive (G : SimpleGraph V)
    [DecidableRel G.Adj] (hC : IsCubic G) (_hconn : G.Connected)
    (_hvt : ∀ u v : V, ∃ φ : G ≃g G, φ u = v) {g : ℕ} (hg : G.egirth = g) :
    ¬ (G.CyclicallyAtLeast (g + 1) ∧ g + 1 ≤ cycleRank G) :=
  not_cyclicallyAtLeast_succ_and_cycleRank_of_isCubic G hC hg

end SimpleGraph
