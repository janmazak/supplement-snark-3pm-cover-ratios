module

public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Combinatorics.SimpleGraph.Paths
public import Cubic.Basic

@[expose] public section

open Finset SimpleGraph

namespace SnarkBounds

/-- If every edge leaving `H` from a vertex of `H` stays in `H` (within `S`),
then any cycle in the induced graph on `S` that meets `H` lies entirely in
`H`. -/
theorem smallCut_cyclicShore_inter {V : Type*} [DecidableEq V]
    (G : SimpleGraph V) (S H : Finset V) {v : (S : Set V)}
    (p : (G.induce (S : Set V)).Walk v v) (hp : p.IsCycle) (hv : v.val ∈ H)
    (hexit : ∀ ⦃u w : V⦄, u ∈ S → u ∈ H → w ∈ S → G.Adj u w → w ∈ H) :
    SimpleGraph.cyclicShore G (S ∩ H) := by
  have hsupport : ∀ {u w : (S : Set V)} (q : (G.induce (S : Set V)).Walk u w),
      u.1 ∈ H → ∀ x ∈ q.support, x.1 ∈ H := by
    intro u w q
    induction q with
    | nil =>
        intro hu x hx
        simp only [Walk.support_nil, List.mem_singleton] at hx
        subst x
        exact hu
    | @cons u w z huw q ih =>
        intro hu x hx
        simp only [Walk.support_cons, List.mem_cons] at hx
        rcases hx with rfl | hx
        · exact hu
        · apply ih _ x hx
          apply hexit u.2 hu w.2
          exact (induce_adj.mp huw)

  let q : G.Walk v.1 v.1 := p.map
    (SimpleGraph.Embedding.induce (G := G) (S : Set V)).toHom
  have hqcycle : q.IsCycle := hp.map
    (SimpleGraph.Embedding.induce (G := G) (S : Set V)).injective
  have hqsupport : ∀ x ∈ q.support, x ∈ (S : Set V) ∩ (H : Set V) := by
    intro x hx
    change x ∈ (p.map
      (SimpleGraph.Embedding.induce (G := G) (S : Set V)).toHom).support at hx
    rw [Walk.support_map] at hx
    rcases List.mem_map.mp hx with ⟨y, hy, hxy⟩
    subst x
    simpa [SimpleGraph.Embedding.induce] using
      (show y.1 ∈ (S : Set V) ∧ y.1 ∈ (H : Set V) from
        ⟨y.2, hsupport p hv y hy⟩)

  have hset : ((S ∩ H : Finset V) : Set V) = (S : Set V) ∩ (H : Set V) := by
    ext x
    simp
  have hqsupport' : ∀ x ∈ q.support,
      x ∈ ((S ∩ H : Finset V) : Set V) := by
    intro x hx
    rw [hset]
    exact hqsupport x hx
  let r := q.induce ((S ∩ H : Finset V) : Set V) hqsupport'
  have hrmap : r.map
      (SimpleGraph.Embedding.induce (G := G) ((S ∩ H : Finset V) : Set V)).toHom = q := by
    exact Walk.map_induce (s := ((S ∩ H : Finset V) : Set V)) q hqsupport'
  have hrcycle : r.IsCycle := by
    rw [← hrmap] at hqcycle
    exact (Walk.isCycle_map_iff_of_injective
      (f := (SimpleGraph.Embedding.induce
        (G := G) ((S ∩ H : Finset V) : Set V)).toHom)
      (SimpleGraph.Embedding.induce
        (G := G) ((S ∩ H : Finset V) : Set V)).injective).1 hqcycle
  unfold SimpleGraph.cyclicShore
  intro hacyclic
  exact hacyclic r hrcycle

end SnarkBounds
