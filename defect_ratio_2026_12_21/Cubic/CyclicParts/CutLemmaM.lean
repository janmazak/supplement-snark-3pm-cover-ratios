module
public import Cubic.CyclicParts.ThreadLiftDisjoint
public import Cubic.Multigraph.PairwiseMeetCubic

@[expose] public section

open scoped Graph

/-!
# Lemma M applied to the thread multigraph

Task A6.5 of the Nedela-Skoviera thread-lifting assembly. Let `G` be a finite simple
graph and `P` a vertex set with every vertex of `P` of inner degree `2` or `3`.
Assume the branch set is nonempty (the A6.3 interface) and that any two `G`-cycles
with support in `P` meet (the A5 interface feeding `threadGraph_cycles_meet`).
Then the thread multigraph `threadGraph G P` satisfies the full hypothesis list of
Lemma M (`Graph.isK4_or_K33_or_theta2_of_pairwise_meet`): finite vertex and edge
sets from `threadGraph_vertexSet_finite` and `threadGraph_edgeSet_finite`, cubicity
on the vertex set from `threadGraph_degree_branch`, and pairwise meeting cycles
from `threadGraph_cycles_meet`. The conclusion is the `(K4 ∨ K33 ∨ Θ2)` disjunction
in the explicit labelled form of Lemma M, ready for the per-case counting of A6.6.
-/

namespace SimpleGraph

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- A6.5: the thread multigraph is `K4`, `K3,3` or `Θ2` in the explicit labelled form
of Lemma M, under the A5 meeting hypothesis and a nonempty branch set. -/
theorem threadGraph_isK4_or_K33_or_theta2 {P : Finset V}
    (hP : ∀ v ∈ P, 2 ≤ innerDeg G P v ∧ innerDeg G P v ≤ 3)
    (hb : (branchSet G P).Nonempty)
    (hmeetG : ∀ {u v : V} (c : G.Walk u u) (d : G.Walk v v),
      c.IsCycle → d.IsCycle → (∀ y ∈ c.support, y ∈ P) →
      (∀ y ∈ d.support, y ∈ P) → ∃ y, y ∈ c.support ∧ y ∈ d.support) :
    (∃ (v : Fin 4 → V) (e : Fin 4 → Fin 4 → Thread G P), Function.Injective v ∧
        (∀ i j, i ≠ j → (threadGraph G P).IsLink (e i j) (v i) (v j)) ∧
        (∀ i j k l, i ≠ j → k ≠ l → e i j = e k l → (i = k ∧ j = l) ∨ (i = l ∧ j = k)) ∧
        V(threadGraph G P) = Set.range v ∧
        E(threadGraph G P) = {g | ∃ i j, i ≠ j ∧ g = e i j}) ∨
    (∃ (a b : Fin 3 → V) (e : Fin 3 → Fin 3 → Thread G P),
        Function.Injective (Sum.elim a b) ∧
        (∀ i j, (threadGraph G P).IsLink (e i j) (a i) (b j)) ∧
        (∀ i j k l, e i j = e k l → i = k ∧ j = l) ∧
        V(threadGraph G P) = Set.range (Sum.elim a b) ∧
        E(threadGraph G P) = {g | ∃ i j, g = e i j}) ∨
    (∃ (x y : V) (g : Fin 3 → Thread G P), x ≠ y ∧ Function.Injective g ∧
        (∀ i, (threadGraph G P).IsLink (g i) x y) ∧
        V(threadGraph G P) = {x, y} ∧ E(threadGraph G P) = Set.range g) := by
  have hVeq : (threadGraph G P).vertexSet = ((branchSet G P : Set V)) := rfl
  have hV : V(threadGraph G P).Finite := threadGraph_vertexSet_finite G P
  have hE : E(threadGraph G P).Finite := threadGraph_edgeSet_finite G P
  have hne : V(threadGraph G P).Nonempty := by
    rw [hVeq]
    exact Finset.coe_nonempty.mpr hb
  have hcub : ∀ x ∈ V(threadGraph G P), (threadGraph G P).degree x = 3 := by
    intro x hx
    rw [hVeq] at hx
    exact threadGraph_degree_branch G hP (Finset.mem_coe.mp hx)
  have hmeet : ∀ C D : Graph.Walk.Cycle (G := threadGraph G P),
      ∃ x, x ∈ C.vertexSupport ∧ x ∈ D.vertexSupport :=
    threadGraph_cycles_meet G hP hmeetG
  exact Graph.isK4_or_K33_or_theta2_of_pairwise_meet (threadGraph G P) hV hE hne hcub hmeet

end SimpleGraph
