module
public import Cubic.CyclicParts.ShortestCycle
public import Mathlib.Combinatorics.SimpleGraph.Girth

@[expose] public section

/-!
# Cycles inside a small set, and thread counts for the exceptional cubic multigraphs

Leaf lemmas for the size bound `|P| ≥ 2k - 3` of task F3 (Nedela-Skoviera Theorem 7 route,
task file section 5.11, Lemma T).

* `SimpleGraph.exists_common_vertex_of_cycles`: if every cycle of `G` has length at least `g` and
  `|A| < 2g`, then two cycles of `G` supported in `A` share a vertex. This is the pairwise-meeting
  property of Lemma T(a) and T(c), proved in `G` itself without any suppression.
* `not_theta2_counting`, `not_k4_counting`, `not_k33_counting`: the arithmetic of Lemma T(d). Let
  `s_e` be the number of internal vertices of the thread `e` of the cubic multigraph `H`
  (`Σ_e s_e = k`). A cycle of `H` through the threads `e ∈ Z` lifts to a cycle of length
  `Σ_{e∈Z} (s_e + 1) ≥ g > k`. Each exceptional multigraph forces `k` below its lower bound
  `t + 4` (`t` the number of branch vertices).
-/

namespace SimpleGraph

variable {V : Type*} [DecidableEq V] {G : SimpleGraph V}

/-- Two cycles of `G` supported in a set `A` with `|A| < 2g` share a vertex, when every cycle of `G`
has length at least `g`. -/
theorem exists_common_vertex_of_cycles {g : ℕ} (hg : (g : ℕ∞) ≤ G.egirth) {A : Finset V}
    {v w : V} {c : G.Walk v v} {d : G.Walk w w} (hc : c.IsCycle) (hd : d.IsCycle)
    (hcA : ∀ x ∈ c.support, x ∈ A) (hdA : ∀ x ∈ d.support, x ∈ A) (hA : A.card < 2 * g) :
    ∃ x, x ∈ c.support ∧ x ∈ d.support := by
  by_contra hno
  have hdisj : Disjoint c.support.toFinset d.support.toFinset := by
    rw [Finset.disjoint_left]
    intro x hx hy
    exact hno ⟨x, List.mem_toFinset.mp hx, List.mem_toFinset.mp hy⟩
  have hunion : c.support.toFinset ∪ d.support.toFinset ⊆ A := by
    intro x hx
    rcases Finset.mem_union.mp hx with h | h
    · exact hcA x (List.mem_toFinset.mp h)
    · exact hdA x (List.mem_toFinset.mp h)
  have hcard := Finset.card_le_card hunion
  rw [Finset.card_union_of_disjoint hdisj, card_support_toFinset_of_isCycle hc,
    card_support_toFinset_of_isCycle hd] at hcard
  have hc' : g ≤ c.length := by exact_mod_cast (le_egirth.1 hg) v c hc
  have hd' : g ≤ d.length := by exact_mod_cast (le_egirth.1 hg) w d hd
  omega

end SimpleGraph

namespace SimpleGraph.ThreadCount

/-- Theta2 (two branch vertices, three threads `a`, `b`, `c` with `s` internal vertices each): the
three digon cycles have lengths `a+b+2`, `b+c+2`, `a+c+2`. Together with `a+b+c = k < g` and
`k ≥ 6` they are impossible. -/
theorem not_theta2_counting {k g a b c : ℕ} (hsum : a + b + c = k) (hk : 6 ≤ k) (hkg : k < g)
    (hab : g ≤ a + b + 2) (hbc : g ≤ b + c + 2) (hac : g ≤ a + c + 2) : False := by
  omega

/-- K4 with thread variables `s_ij` (internal vertex counts, `Σ = k`). Its four triangles have
lengths `s_ij + s_ik + s_jk + 3`; each thread lies in two of them. With `k ≥ 8` and `k < g`,
impossible. -/
theorem not_k4_counting {k g s12 s13 s14 s23 s24 s34 : ℕ}
    (hsum : s12 + s13 + s14 + s23 + s24 + s34 = k) (hk : 8 ≤ k) (hkg : k < g)
    (h123 : g ≤ s12 + s13 + s23 + 3) (h124 : g ≤ s12 + s14 + s24 + 3)
    (h134 : g ≤ s13 + s14 + s34 + 3) (h234 : g ≤ s23 + s24 + s34 + 3) : False := by
  omega

/-- K3,3 with thread variables `s_ij` for the edge `a_i b_j` (internal vertex counts, `Σ = k`).
The 4-cycle on the row pair `{i, i'}` and column pair `{j, j'}` has length
`s_ij + s_i'j + s_i'j' + s_ij' + 4`. Four of the nine 4-cycles (row pair × column pair:
`{1,2}×{2,3}`, `{1,3}×{1,2}`, `{1,3}×{1,3}`, `{2,3}×{2,3}`) already cover every thread except
`s_21`, exactly twice each, and suffice: with `k ≥ 10` and `k < g`, impossible. -/
theorem not_k33_counting {k g s11 s12 s13 s21 s22 s23 s31 s32 s33 : ℕ}
    (hsum : s11 + s12 + s13 + s21 + s22 + s23 + s31 + s32 + s33 = k)
    (hk : 10 ≤ k) (hkg : k < g)
    (h3 : g ≤ s12 + s22 + s23 + s13 + 4)
    (h4 : g ≤ s11 + s31 + s32 + s12 + 4) (h5 : g ≤ s11 + s31 + s33 + s13 + 4)
    (h9 : g ≤ s22 + s32 + s33 + s23 + 4) : False := by
  omega

end SimpleGraph.ThreadCount
