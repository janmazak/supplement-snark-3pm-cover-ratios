module
public import Cubic.CyclicParts.SmallCyclicPart.Common
public import Cubic.CyclicParts.CutCounting
public import Mathlib.Algebra.BigOperators.Fin

@[expose] public section

/-!
# The K3,3 case of Lemma M for the small cyclic part

Task A6.7, K3,3 case. Lemma M gives six branch vertices `a 0, a 1, a 2, b 0, b 1, b 2` and nine
threads `e i j` joining `a i` to `b j`. For rows `i ≠ i'` and columns `j ≠ j'` the four threads
`e i j, e i' j, e i' j', e i j'` form a 4-cycle of the thread multigraph (`cycle4`). Four such
4-cycles cover all threads except `e 1 0`, twice each, and `k33_lift_false` (`k ≥ 10`) gives the
contradiction with `k < g`.
-/

open scoped Graph

namespace SimpleGraph

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- The K3,3 case of Lemma M cannot occur under `|P| ≤ 2k - 4` and `k < g`. -/
theorem lemmaM_k33_false {P : Finset V} [Fintype (Thread G P)] {k g : ℕ}
    (hg : (g : ℕ∞) ≤ G.egirth) (hkg : k < g)
    (hP : ∀ v ∈ P, 2 ≤ innerDeg G P v ∧ innerDeg G P v ≤ 3)
    (hPt : P.card = k + (branchSet G P).card) (hle : P.card ≤ 2 * k - 4)
    (hsum : ∑ t : Thread G P, thrInner G t = k)
    (hK33 : ∃ (a b : Fin 3 → V) (e : Fin 3 → Fin 3 → Thread G P),
      Function.Injective (Sum.elim a b) ∧
      (∀ i j, (threadGraph G P).IsLink (e i j) (a i) (b j)) ∧
      (∀ i j k l, e i j = e k l → i = k ∧ j = l) ∧
      V(threadGraph G P) = Set.range (Sum.elim a b) ∧
      E(threadGraph G P) = {x | ∃ i j, x = e i j}) : False := by
  classical
  obtain ⟨a, b, e, hinj, hlink, hfull, hV, hE⟩ := hK33
  have hVeq : (threadGraph G P).vertexSet = ((branchSet G P : Set V)) := rfl
  have hvB : ∀ p : Fin 3 ⊕ Fin 3, Sum.elim a b p ∈ branchSet G P := by
    intro p
    have hm : Sum.elim a b p ∈ V(threadGraph G P) := by rw [hV]; exact Set.mem_range_self p
    rw [hVeq] at hm
    exact Finset.mem_coe.mp hm
  have hcard : (branchSet G P).card = 6 := by
    have hB : branchSet G P = Finset.univ.image (Sum.elim a b) := by
      ext z
      rw [Finset.mem_image]
      constructor
      · intro hz
        have hzV : z ∈ V(threadGraph G P) := by rw [hVeq]; exact Finset.mem_coe.mpr hz
        rw [hV] at hzV
        obtain ⟨p, rfl⟩ := Set.mem_range.mp hzV
        exact ⟨p, Finset.mem_univ _, rfl⟩
      · rintro ⟨p, -, rfl⟩
        exact hvB p
    rw [hB, Finset.card_image_of_injective _ hinj]
    simp
  -- the thread family is injective on index pairs
  have hfullP : Function.Injective (fun p : Fin 3 × Fin 3 => e p.1 p.2) := by
    rintro ⟨i, j⟩ ⟨k, l⟩ h
    obtain ⟨h1, h2⟩ := hfull i j k l h
    rw [h1, h2]
  -- every thread is some `e i j`
  have hsurj : Finset.univ.image (fun p : Fin 3 × Fin 3 => e p.1 p.2) =
      (Finset.univ : Finset (Thread G P)) := by
    ext t
    refine ⟨fun _ => Finset.mem_univ _, fun _ => ?_⟩
    have ht := thread_mem_edgeSet G t
    rw [hE] at ht
    obtain ⟨i, j, rfl⟩ := ht
    exact Finset.mem_image.mpr ⟨(i, j), Finset.mem_univ _, rfl⟩
  have hsum9 : thrInner G (e 0 0) + thrInner G (e 0 1) + thrInner G (e 0 2) +
      thrInner G (e 1 0) + thrInner G (e 1 1) + thrInner G (e 1 2) +
      thrInner G (e 2 0) + thrInner G (e 2 1) + thrInner G (e 2 2) = k := by
    rw [← hsurj, Finset.sum_image (fun _ _ _ _ h => hfullP h)] at hsum
    simp only [Fintype.sum_prod_type, Fin.sum_univ_three] at hsum
    omega
  -- a 4-cycle on rows `i ≠ i'` and columns `j ≠ j'`: `a i - b j - a i' - b j' - a i`
  have cycle4 : ∀ i i' j j' : Fin 3, i ≠ i' → j ≠ j' →
      ∃ (u : V) (q : G.Walk u u), q.IsCycle ∧
        q.length = (thrInner G (e i j) + 1) + (thrInner G (e i' j) + 1) +
          (thrInner G (e i' j') + 1) + (thrInner G (e i j') + 1) := by
    intro i i' j j' hii hjj
    have hnd : [(i, j), (i', j), (i', j'), (i, j')].Nodup := by
      simp [List.nodup_cons, hii, hii.symm, hjj]
    have hnd2 : [Sum.inl i, Sum.inr j, Sum.inl i', Sum.inr j'].Nodup := by
      simp [List.nodup_cons, hii, hjj]
    have hC : (cycleOfWalk (Graph.Walk.cons (e i j) (hlink i j)
        (Graph.Walk.cons (e i' j) (hlink i' j).symm
          (Graph.Walk.cons (e i' j') (hlink i' j')
            (Graph.Walk.cons (e i j') (hlink i j').symm (Graph.Walk.nil (a i))))))
        (by simp [Graph.Walk.length])
        (by
          simp only [Graph.Walk.IsTrail, Graph.Walk.edges]
          exact List.Nodup.map hfullP hnd)
        (by
          simp only [Graph.Walk.tails]
          exact List.Nodup.map hinj hnd2)).walk.edges =
        [e i j, e i' j, e i' j', e i j'] := rfl
    have hN : (([e i j, e i' j, e i' j', e i j'] : List (Thread G P)).map
        fun t => thrInner G t + 1).sum =
        (thrInner G (e i j) + 1) + (thrInner G (e i' j) + 1) +
          (thrInner G (e i' j') + 1) + (thrInner G (e i j') + 1) := by
      simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
      omega
    exact lift_cycle_eq G hP hC hN
  obtain ⟨u1, q1, hq1, hl1⟩ := cycle4 0 1 1 2 (by decide) (by decide)
  obtain ⟨u2, q2, hq2, hl2⟩ := cycle4 0 2 0 1 (by decide) (by decide)
  obtain ⟨u3, q3, hq3, hl3⟩ := cycle4 0 2 0 2 (by decide) (by decide)
  obtain ⟨u4, q4, hq4, hl4⟩ := cycle4 1 2 1 2 (by decide) (by decide)
  exact k33_lift_false G hg hcard hPt hle hsum9 hkg ⟨u1, q1, hq1, by omega⟩
    ⟨u2, q2, hq2, by omega⟩ ⟨u3, q3, hq3, by omega⟩ ⟨u4, q4, hq4, by omega⟩

end SimpleGraph
