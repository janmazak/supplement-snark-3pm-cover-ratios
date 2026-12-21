module
public import Cubic.CyclicParts.SmallCyclicPart.Common
public import Cubic.CyclicParts.CutCounting

@[expose] public section

/-!
# The Theta2 case of Lemma M for the small cyclic part

Task A6.7, Theta2 case. Lemma M gives two branch vertices `x ≠ y` joined by three threads
`g 0, g 1, g 2`, and no other threads or branch vertices. Each pair of threads forms a digon
(`Graph.parallelDigonCycle`), whose lift has length `(a + 1) + (b + 1)` for the interior
lengths `a, b` of the two threads. The three digon lengths are at least `g` and the counting
lemma `theta2_lift_false` (with `k ≥ 6`) gives the contradiction with `k < g`.
-/

open scoped Graph

namespace SimpleGraph

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- The Theta2 case of Lemma M cannot occur under `|P| ≤ 2k - 4` and `k < g`. -/
theorem lemmaM_theta2_false {P : Finset V} [Fintype (Thread G P)] {k g : ℕ}
    (hg : (g : ℕ∞) ≤ G.egirth) (hkg : k < g)
    (hP : ∀ v ∈ P, 2 ≤ innerDeg G P v ∧ innerDeg G P v ≤ 3)
    (hPt : P.card = k + (branchSet G P).card) (hle : P.card ≤ 2 * k - 4)
    (hsum : ∑ t : Thread G P, thrInner G t = k)
    (hTh : ∃ (x y : V) (t : Fin 3 → Thread G P), x ≠ y ∧ Function.Injective t ∧
      (∀ i, (threadGraph G P).IsLink (t i) x y) ∧ V(threadGraph G P) = {x, y} ∧
      E(threadGraph G P) = Set.range t) : False := by
  classical
  obtain ⟨x, y, t, hxy, htinj, hlink, hV, hE⟩ := hTh
  have hVeq : (threadGraph G P).vertexSet = ((branchSet G P : Set V)) := rfl
  have hcard : (branchSet G P).card = 2 := by
    have hB : branchSet G P = {x, y} := by
      ext z
      constructor
      · intro hz
        have hzV : z ∈ V(threadGraph G P) := by rw [hVeq]; exact Finset.mem_coe.mpr hz
        rw [hV] at hzV
        simpa using hzV
      · intro hz
        have hzV : z ∈ V(threadGraph G P) := by
          rw [hV]
          simpa using hz
        rw [hVeq] at hzV
        exact Finset.mem_coe.mp hzV
    rw [hB, Finset.card_pair hxy]
  have huniv : (Finset.univ : Finset (Thread G P)) = {t 0, t 1, t 2} := by
    ext z
    simp only [Finset.mem_univ, true_iff, Finset.mem_insert, Finset.mem_singleton]
    have hz := thread_mem_edgeSet G z
    rw [hE] at hz
    obtain ⟨i, rfl⟩ := hz
    fin_cases i <;> simp
  have d01 : t 0 ≠ t 1 := fun h => (by decide : (0 : Fin 3) ≠ 1) (htinj h)
  have d02 : t 0 ≠ t 2 := fun h => (by decide : (0 : Fin 3) ≠ 2) (htinj h)
  have d12 : t 1 ≠ t 2 := fun h => (by decide : (1 : Fin 3) ≠ 2) (htinj h)
  have h0 : t 0 ∉ ({t 1, t 2} : Finset (Thread G P)) := by simp [d01, d02]
  have h1 : t 1 ∉ ({t 2} : Finset (Thread G P)) := by simp [d12]
  rw [huniv, Finset.sum_insert h0, Finset.sum_insert h1, Finset.sum_singleton] at hsum
  have hsum3 : thrInner G (t 0) + thrInner G (t 1) + thrInner G (t 2) = k := by omega
  -- the digon on two distinct threads of the theta graph lifts to a cycle
  have dig : ∀ i j : Fin 3, i ≠ j → ∃ (u : V) (q : G.Walk u u), q.IsCycle ∧
      q.length = (thrInner G (t i) + 1) + (thrInner G (t j) + 1) := by
    intro i j hij
    have htne : t i ≠ t j := fun h => hij (htinj h)
    have hC : (Graph.parallelDigonCycle (hlink i) (hlink j) htne hxy).walk.edges =
        [t i, t j] := by
      simp [Graph.parallelDigonCycle, Graph.Walk.edges]
    have hN : (([t i, t j] : List (Thread G P)).map fun s => thrInner G s + 1).sum =
        (thrInner G (t i) + 1) + (thrInner G (t j) + 1) := by
      simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
      omega
    exact lift_cycle_eq G hP hC hN
  exact theta2_lift_false G hg hcard hPt hle hsum3 hkg (dig 0 1 (by decide))
    (dig 1 2 (by decide)) (dig 0 2 (by decide))

end SimpleGraph
