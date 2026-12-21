module
public import Cubic.CyclicParts.ThreadInnerCount

@[expose] public section

namespace SimpleGraph

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- Two thread classes sharing a vertex of `thrVerts` coincide: the vertex lies off the
branch set, so both representatives run through it and agree up to reversal. -/
theorem thrVerts_eq {P : Finset V}
    (hP : ∀ v ∈ P, 2 ≤ innerDeg G P v ∧ innerDeg G P v ≤ 3)
    {t t' : Thread G P} {x : V}
    (ht : x ∈ thrVerts G t) (ht' : x ∈ thrVerts G t') : t = t' := by
  obtain ⟨a, rfl⟩ := exists_threadMk G t
  obtain ⟨b, rfl⟩ := exists_threadMk G t'
  rw [thrVerts_threadMk] at ht ht'
  have hxB : x ∉ branchSet G P := (Finset.mem_sdiff.1 ht).2
  have ha : x ∈ a.2.2.1.support := List.mem_toFinset.1 (Finset.mem_sdiff.1 ht).1
  have hb : x ∈ b.2.2.1.support := List.mem_toFinset.1 (Finset.mem_sdiff.1 ht').1
  exact threadMk_eq_of_support G a b
    (support_eq_or_reverse_of_mem G hP a.2.2.2 b.2.2.2 ha hb hxB)

end SimpleGraph
