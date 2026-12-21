module
public import Cubic.CyclicParts.ThreadCubic
public import Cubic.CyclicParts.ThreadInnerCount

@[expose] public section

/-!
# Distinct thread classes share no edge

Leaf module for the thread lifting work. Setting: `G` finite simple, `P` finite with
every vertex of `P` of degree `2` or `3` in `G[P]`, branch set `B = branchSet G P`.

Main result `thread_edge_disjoint`: if two thread walks share an edge `s(u, w)`, they
define the same class. Both ends lie in `P` (`IsThread.inP`). A non-branch end forces
the supports to agree up to reversal (`support_eq_or_reverse_of_mem`); two branch ends
force both supports to be `[u, w]` or `[w, u]` (`support_pair_of_edge`). Either way the
classes agree (`threadMk_eq_of_support`).
-/

namespace SimpleGraph

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- Two thread walks in different classes have no common edge. -/
theorem thread_edge_disjoint {P : Finset V}
    (hP : ∀ v ∈ P, 2 ≤ innerDeg G P v ∧ innerDeg G P v ≤ 3)
    {a c : ThreadWalk G P} (hne : threadMk G a ≠ threadMk G c)
    {e : Sym2 V} (ha : e ∈ a.2.2.1.edges) (hc : e ∈ c.2.2.1.edges) : False := by
  revert ha hc
  refine Sym2.inductionOn e (fun u w => ?_)
  intro ha hc
  have hadj : G.Adj u w := by
    have hmem := a.2.2.1.edges_subset_edgeSet ha
    rwa [mem_edgeSet] at hmem
  by_cases huB : u ∈ branchSet G P
  · by_cases hwB : w ∈ branchSet G P
    · have hsup : a.2.2.1.support = c.2.2.1.support ∨
          a.2.2.1.support = c.2.2.1.reverse.support := by
        rcases support_pair_of_edge G a.2.2.2 hadj huB hwB ha with h1 | h1 <;>
          rcases support_pair_of_edge G c.2.2.2 hadj huB hwB hc with h2 | h2 <;>
          simp [Walk.support_reverse, h1, h2]
      exact hne (threadMk_eq_of_support G a c hsup)
    · have hw1 : w ∈ a.2.2.1.support := a.2.2.1.snd_mem_support_of_mem_edges ha
      have hw2 : w ∈ c.2.2.1.support := c.2.2.1.snd_mem_support_of_mem_edges hc
      exact hne (threadMk_eq_of_support G a c
        (support_eq_or_reverse_of_mem G hP a.2.2.2 c.2.2.2 hw1 hw2 hwB))
  · have hu1 : u ∈ a.2.2.1.support := a.2.2.1.fst_mem_support_of_mem_edges ha
    have hu2 : u ∈ c.2.2.1.support := c.2.2.1.fst_mem_support_of_mem_edges hc
    exact hne (threadMk_eq_of_support G a c
      (support_eq_or_reverse_of_mem G hP a.2.2.2 c.2.2.2 hu1 hu2 huB))

end SimpleGraph
