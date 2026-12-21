module
public import Cubic.CyclicParts.SmallCyclicPart.Common
public import Cubic.CyclicParts.CutCounting

@[expose] public section

/-!
# The K4 case of Lemma M for the small cyclic part

Task A6.7, K4 case. Lemma M gives four branch vertices `v 0, ..., v 3` and an ordered family of
threads `e i j` (`i ≠ j`). The orientation `e j i = e i j` is derived from the degree bound
(`four_incident`). Then the six threads are `e 0 1, e 0 2, e 0 3, e 1 2, e 1 3, e 2 3`, and the
four triangles lift to cycles of length `(Σ over the triangle) + 3 ≥ g`. Counting
(`k4_lift_false`, `k ≥ 8`) gives the contradiction with `k < g`.
-/

open scoped Graph

namespace SimpleGraph

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- The K4 case of Lemma M cannot occur under `|P| ≤ 2k - 4` and `k < g`. -/
theorem lemmaM_k4_false {P : Finset V} [Fintype (Thread G P)] {k g : ℕ}
    (hg : (g : ℕ∞) ≤ G.egirth) (hkg : k < g)
    (hP : ∀ v ∈ P, 2 ≤ innerDeg G P v ∧ innerDeg G P v ≤ 3)
    (hPt : P.card = k + (branchSet G P).card) (hle : P.card ≤ 2 * k - 4)
    (hsum : ∑ t : Thread G P, thrInner G t = k)
    (hK4 : ∃ (v : Fin 4 → V) (e : Fin 4 → Fin 4 → Thread G P), Function.Injective v ∧
      (∀ i j, i ≠ j → (threadGraph G P).IsLink (e i j) (v i) (v j)) ∧
      (∀ i j k l, i ≠ j → k ≠ l → e i j = e k l → (i = k ∧ j = l) ∨ (i = l ∧ j = k)) ∧
      V(threadGraph G P) = Set.range v ∧
      E(threadGraph G P) = {x | ∃ i j, i ≠ j ∧ x = e i j}) : False := by
  classical
  obtain ⟨v, e, hinj, hlink, hdist, hV, hE⟩ := hK4
  have hVeq : (threadGraph G P).vertexSet = ((branchSet G P : Set V)) := rfl
  have hvB : ∀ i, v i ∈ branchSet G P := by
    intro i
    have hm : v i ∈ V(threadGraph G P) := by rw [hV]; exact Set.mem_range_self i
    rw [hVeq] at hm
    exact Finset.mem_coe.mp hm
  have hcard : (branchSet G P).card = 4 := by
    have hB : branchSet G P = Finset.univ.image v := by
      ext z
      rw [Finset.mem_image]
      constructor
      · intro hz
        have hzV : z ∈ V(threadGraph G P) := by rw [hVeq]; exact Finset.mem_coe.mpr hz
        rw [hV] at hzV
        obtain ⟨i, rfl⟩ := Set.mem_range.mp hzV
        exact ⟨i, Finset.mem_univ _, rfl⟩
      · rintro ⟨i, -, rfl⟩
        exact hvB i
    rw [hB, Finset.card_image_of_injective _ hinj]
    simp
  -- distinct ordered labels give distinct threads unless they are the same unordered pair
  have hne : ∀ a b c d : Fin 4, a ≠ b → c ≠ d → ¬(a = c ∧ b = d) → ¬(a = d ∧ b = c) →
      e a b ≠ e c d := fun a b c d hab hcd h1 h2 h => (hdist a b c d hab hcd h).elim h1 h2
  -- orientation: the thread between two branch vertices does not depend on the order
  have hsymm : ∀ i j k l : Fin 4, i ≠ j → i ≠ k → i ≠ l → j ≠ k → j ≠ l → k ≠ l →
      e j i = e i j := by
    intro i j k l hij hik hil hjk hjl hkl
    by_contra hcon
    refine four_incident G hP (hvB i) (hlink i j hij).inc_left (hlink i k hik).inc_left
      (hlink i l hil).inc_left (hlink j i hij.symm).symm.inc_left ?_ ?_ ?_ ?_ ?_ ?_
    · exact hne i j i k hij hik (fun h => hjk h.2) (fun h => hik h.1)
    · exact hne i j i l hij hil (fun h => hjl h.2) (fun h => hil h.1)
    · exact Ne.symm hcon
    · exact hne i k i l hik hil (fun h => hkl h.2) (fun h => hil h.1)
    · exact hne i k j i hik hij.symm (fun h => hij h.1) (fun h => hjk h.2.symm)
    · exact hne i l j i hil hij.symm (fun h => hij h.1) (fun h => hjl h.2.symm)
  have s10 : e 1 0 = e 0 1 := hsymm 0 1 2 3 (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide)
  have s20 : e 2 0 = e 0 2 := hsymm 0 2 1 3 (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide)
  have s30 : e 3 0 = e 0 3 := hsymm 0 3 1 2 (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide)
  have s21 : e 2 1 = e 1 2 := hsymm 1 2 0 3 (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide)
  have s31 : e 3 1 = e 1 3 := hsymm 1 3 0 2 (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide)
  have s32 : e 3 2 = e 2 3 := hsymm 2 3 0 1 (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide)
  -- the six unordered threads are pairwise distinct
  have d01_02 : e 0 1 ≠ e 0 2 := hne _ _ _ _ (by decide) (by decide) (by decide) (by decide)
  have d01_03 : e 0 1 ≠ e 0 3 := hne _ _ _ _ (by decide) (by decide) (by decide) (by decide)
  have d01_12 : e 0 1 ≠ e 1 2 := hne _ _ _ _ (by decide) (by decide) (by decide) (by decide)
  have d01_13 : e 0 1 ≠ e 1 3 := hne _ _ _ _ (by decide) (by decide) (by decide) (by decide)
  have d01_23 : e 0 1 ≠ e 2 3 := hne _ _ _ _ (by decide) (by decide) (by decide) (by decide)
  have d02_03 : e 0 2 ≠ e 0 3 := hne _ _ _ _ (by decide) (by decide) (by decide) (by decide)
  have d02_12 : e 0 2 ≠ e 1 2 := hne _ _ _ _ (by decide) (by decide) (by decide) (by decide)
  have d02_13 : e 0 2 ≠ e 1 3 := hne _ _ _ _ (by decide) (by decide) (by decide) (by decide)
  have d02_23 : e 0 2 ≠ e 2 3 := hne _ _ _ _ (by decide) (by decide) (by decide) (by decide)
  have d03_12 : e 0 3 ≠ e 1 2 := hne _ _ _ _ (by decide) (by decide) (by decide) (by decide)
  have d03_13 : e 0 3 ≠ e 1 3 := hne _ _ _ _ (by decide) (by decide) (by decide) (by decide)
  have d03_23 : e 0 3 ≠ e 2 3 := hne _ _ _ _ (by decide) (by decide) (by decide) (by decide)
  have d12_13 : e 1 2 ≠ e 1 3 := hne _ _ _ _ (by decide) (by decide) (by decide) (by decide)
  have d12_23 : e 1 2 ≠ e 2 3 := hne _ _ _ _ (by decide) (by decide) (by decide) (by decide)
  have d13_23 : e 1 3 ≠ e 2 3 := hne _ _ _ _ (by decide) (by decide) (by decide) (by decide)
  have hmemS : ∀ i j : Fin 4, i ≠ j →
      e i j ∈ ({e 0 1, e 0 2, e 0 3, e 1 2, e 1 3, e 2 3} : Finset (Thread G P)) := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> first
      | exact absurd rfl hij
      | simp [s10, s20, s30, s21, s31, s32]
  have huniv : (Finset.univ : Finset (Thread G P)) =
      {e 0 1, e 0 2, e 0 3, e 1 2, e 1 3, e 2 3} := by
    ext t
    simp only [Finset.mem_univ, true_iff]
    have ht := thread_mem_edgeSet G t
    rw [hE] at ht
    obtain ⟨i, j, hij, rfl⟩ := ht
    exact hmemS i j hij
  have hsum6 : thrInner G (e 0 1) + thrInner G (e 0 2) + thrInner G (e 0 3) +
      thrInner G (e 1 2) + thrInner G (e 1 3) + thrInner G (e 2 3) = k := by
    have h1 : e 0 1 ∉ ({e 0 2, e 0 3, e 1 2, e 1 3, e 2 3} : Finset (Thread G P)) := by
      simp [d01_02, d01_03, d01_12, d01_13, d01_23]
    have h2 : e 0 2 ∉ ({e 0 3, e 1 2, e 1 3, e 2 3} : Finset (Thread G P)) := by
      simp [d02_03, d02_12, d02_13, d02_23]
    have h3 : e 0 3 ∉ ({e 1 2, e 1 3, e 2 3} : Finset (Thread G P)) := by
      simp [d03_12, d03_13, d03_23]
    have h4 : e 1 2 ∉ ({e 1 3, e 2 3} : Finset (Thread G P)) := by
      simp [d12_13, d12_23]
    have h5 : e 1 3 ∉ ({e 2 3} : Finset (Thread G P)) := by
      simp [d13_23]
    rw [huniv] at hsum
    rw [Finset.sum_insert h1, Finset.sum_insert h2, Finset.sum_insert h3,
      Finset.sum_insert h4, Finset.sum_insert h5, Finset.sum_singleton] at hsum
    omega
  -- the triangle on three distinct branch vertices, as a cycle of the thread multigraph
  have tri : ∀ i j k : Fin 4, i ≠ j → j ≠ k → i ≠ k →
      ∃ C : Graph.Walk.Cycle (G := threadGraph G P),
        C.walk.edges = [e i j, e j k, e i k] := by
    intro i j k hij hjk hik
    have hv : ∀ a b : Fin 4, a ≠ b → v a ≠ v b := fun a b h hc => h (hinj hc)
    have n1 : e i j ≠ e j k := hne _ _ _ _ hij hjk (fun h => hij h.1) (fun h => hik h.1)
    have n2 : e i j ≠ e i k := hne _ _ _ _ hij hik (fun h => hjk h.2) (fun h => hik h.1)
    have n3 : e j k ≠ e i k := hne _ _ _ _ hjk hik (fun h => hij h.1.symm) (fun h => hjk h.1)
    exact ⟨cycleOfWalk (Graph.Walk.cons (e i j) (hlink i j hij)
      (Graph.Walk.cons (e j k) (hlink j k hjk)
        (Graph.Walk.cons (e i k) (hlink i k hik).symm (Graph.Walk.nil (v i)))))
      (by simp [Graph.Walk.length])
      (by simp [Graph.Walk.IsTrail, Graph.Walk.edges, n1, n2, n3])
      (by simp [Graph.Walk.tails, hv i j hij, hv i k hik, hv j k hjk]),
      by simp [cycleOfWalk, Graph.Walk.edges]⟩
  have tri_len : ∀ i j k : Fin 4, i ≠ j → j ≠ k → i ≠ k →
      ∃ (u : V) (q : G.Walk u u), q.IsCycle ∧
        q.length = (thrInner G (e i j) + 1) + (thrInner G (e j k) + 1) +
          (thrInner G (e i k) + 1) := by
    intro i j k hij hjk hik
    obtain ⟨C, hC⟩ := tri i j k hij hjk hik
    have hN : (([e i j, e j k, e i k] : List (Thread G P)).map fun t => thrInner G t + 1).sum =
        (thrInner G (e i j) + 1) + (thrInner G (e j k) + 1) + (thrInner G (e i k) + 1) := by
      simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
      omega
    exact lift_cycle_eq G hP hC hN
  obtain ⟨u1, q1, hq1, hl1⟩ := tri_len 0 1 2 (by decide) (by decide) (by decide)
  obtain ⟨u2, q2, hq2, hl2⟩ := tri_len 0 1 3 (by decide) (by decide) (by decide)
  obtain ⟨u3, q3, hq3, hl3⟩ := tri_len 0 2 3 (by decide) (by decide) (by decide)
  obtain ⟨u4, q4, hq4, hl4⟩ := tri_len 1 2 3 (by decide) (by decide) (by decide)
  exact k4_lift_false G hg hcard hPt hle hsum6 hkg ⟨u1, q1, hq1, by omega⟩
    ⟨u2, q2, hq2, by omega⟩ ⟨u3, q3, hq3, by omega⟩ ⟨u4, q4, hq4, by omega⟩

end SimpleGraph
