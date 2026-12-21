module
public import Cubic.CyclicParts.ThreadInnerCount
public import Cubic.CyclicParts.CutDegrees

@[expose] public section

/-!
# Interior thread count equals the boundary size

Let `G` be a finite simple cubic graph and `P` a vertex set with independent edge
boundary. If every vertex of `P` is joined inside `P` to a branch vertex, then the
interior lengths of the threads add up to the size of the edge boundary.
-/

namespace SimpleGraph

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- The interior lengths of the threads add up to the size of the edge boundary, when the
boundary is independent and every vertex of `P` is joined inside `P` to a branch vertex. -/
theorem sum_thrInner_eq_boundary_card {P : Finset V} {k : ℕ}
    (hC : IsCubic G)
    (hind : IndependentEdges (edgeBoundary G P))
    (hk : (edgeBoundary G P).card = k)
    (hconn : ∀ x ∈ P, ∃ b ∈ branchSet G P, ∃ w : G.Walk x b, ∀ y ∈ w.support, y ∈ P)
    [Fintype (Thread G P)] :
    ∑ t : Thread G P, thrInner G t = k := by
  have hP : ∀ v ∈ P, 2 ≤ innerDeg G P v ∧ innerDeg G P v ≤ 3 :=
    fun v hv => ⟨cut_innerDeg_ge_two G hC hind hv, innerDeg_le_three_of_cubic G hC P v⟩
  have hsdiff : P \ branchSet G P = P.filter (fun v => innerDeg G P v = 2) := by
    ext v
    by_cases hvP : v ∈ P
    · by_cases hvB : v ∈ branchSet G P
      · have hmem : v ∈ P.filter (fun v => innerDeg G P v = 3) := hvB
        have h3 : innerDeg G P v = 3 := (Finset.mem_filter.mp hmem).2
        simp [Finset.mem_sdiff, Finset.mem_filter, hvP, hvB, h3]
      · have h2 : innerDeg G P v = 2 := innerDeg_eq_two G hP hvP hvB
        simp [Finset.mem_sdiff, Finset.mem_filter, hvP, hvB, h2]
    · simp [Finset.mem_sdiff, Finset.mem_filter, hvP]
  rw [sum_thrInner_eq G hP hconn, hsdiff, cut_degree_two_count G hC hind, hk]

end SimpleGraph
