module

public import SnarkBounds.CC4CubeStep
public import SnarkBounds.CC4Direction

@[expose] public section

namespace SnarkBounds

open Finset

/-- Homogeneous edge-sum equations for the quotient argument. Instead of choosing
a vertex of the section of the cube, maximize the number of saturated edges.
If the remaining edges outnumber the equations, a nonzero direction supported
on them lets us reach one more face while keeping all previously fixed values. -/
theorem cc4_saturate_edge_sums {V : Type*} [DecidableEq V] {ι : Type*} [Fintype ι]
    (E : Finset (Sym2 V)) (A : ι → Finset (Sym2 V)) :
    ∃ (h : Sym2 V → ℝ) (T : Finset (Sym2 V)), T ⊆ E ∧
      (∀ i, ∑ e ∈ A i, h e = 0) ∧ (∀ e ∈ E, |h e| ≤ 1) ∧
      (∀ e ∈ T, |h e| = 1) ∧ E.card ≤ Fintype.card ι + T.card := by
  classical
  let feasible (T : Finset (Sym2 V)) := ∃ h : Sym2 V → ℝ,
    (∀ i, ∑ e ∈ A i, h e = 0) ∧ (∀ e ∈ E, |h e| ≤ 1) ∧ T = E.filter (fun e => |h e| = 1)
  let family := E.powerset.filter feasible
  have hn : family.Nonempty := by
    refine ⟨∅, mem_filter.mpr ⟨mem_powerset.mpr (empty_subset _), fun _ => 0, ?_⟩⟩
    simp
  obtain ⟨T, ht, hmax⟩ := exists_max_image family card hn
  obtain ⟨htE, h, hA, hb, hs⟩ := mem_filter.mp ht
  have hsub := mem_powerset.mp htE
  have hs' (e) : e ∈ T ↔ e ∈ E ∧ |h e| = 1 := by rw [hs, mem_filter]
  refine ⟨h, T, hsub, hA, hb, fun e he => ((hs' e).mp he).2, ?_⟩
  by_contra! hlt
  have hdim : Fintype.card ι < (E \ T).card := by
    have := card_sdiff_add_card_eq_card hsub
    omega
  obtain ⟨g, hg, ⟨e, he, hne⟩, hgA⟩ := cc4_free_direction A (E \ T) hdim
  have hfixed (a) (ha : a ∈ T) : g a = 0 :=
    hg a (fun ha' => (mem_sdiff.mp ha').2 ha)
  obtain ⟨t, hbox, a, ha, hga, hnew⟩ :=
    cc4_cube_step E h g hb ⟨e, (mem_sdiff.mp he).1, hne⟩
  let T' := E.filter (fun x => |h x + t * g x| = 1)
  have hmore : T' ∈ family := by
    refine mem_filter.mpr ⟨mem_powerset.mpr (filter_subset _ _),
      fun x => h x + t * g x, ?_, hbox, rfl⟩
    intro i
    rw [sum_add_distrib, ← mul_sum, hA, hgA, mul_zero, add_zero]
  have hstrict : T ⊂ T' := by
    constructor
    · intro x hx
      refine mem_filter.mpr ⟨hsub hx, ?_⟩
      rw [hfixed x hx, mul_zero, add_zero]
      exact ((hs' x).mp hx).2
    · exact fun hle => hga (hfixed a (hle (mem_filter.mpr ⟨ha, hnew⟩)))
  exact (card_lt_card hstrict).not_ge (hmax _ hmore)

end SnarkBounds
