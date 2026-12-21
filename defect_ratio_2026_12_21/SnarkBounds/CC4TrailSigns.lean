module

public import SnarkBounds.CC4CycleSigns

@[expose] public section

namespace SnarkBounds
open Finset SimpleGraph Cubic.Matching
open scoped Classical

variable {V : Type*} [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj] (F : PerfectMatchingEdges G)

/-- Alternating signs on a trail in the complementary factor cancel except
for the initial and final contributions, even when the endpoints coincide. -/
theorem cc4_trail_signs {u v : V} (p : (twoFactorGraph (G.edgeFinset \ F.val)).Walk u v)
    (hn : p.edges.Nodup) :
    ∃ w : Sym2 V → ℝ,
      (∀ e, |w e| = if e ∈ p.edges then 1 else 0) ∧
      (∀ a, (∑ e ∈ incident G a \ F.val, w e) =
        (if a = u then 1 else 0) - (-1 : ℝ) ^ p.length * (if a = v then 1 else 0)) := by
  induction p with
  | nil => exact ⟨fun _ => 0, by simp, by simp⟩
  | @cons x y z h q ih =>
    simp only [Walk.edges_cons, List.nodup_cons] at hn
    obtain ⟨wt, hw, hs⟩ := ih hn.2
    have hz : wt s(x,y) = 0 := abs_eq_zero.mp (by rw [hw, ite_eq_right hn.1])
    refine ⟨fun e => (if e = s(x,y) then 1 else 0) - wt e, ?_, ?_⟩
    · intro e
      by_cases he : e = s(x,y)
      · subst e
        simp [hz]
      · simp [he, hw]
    · intro a
      have hedge : s(x,y) ∈ G.edgeFinset \ F.val := by
        rw [← cc4_factor_edges G F]
        exact mem_edgeFinset.mpr h
      obtain ⟨hg, hf⟩ := mem_sdiff.mp hedge
      have hhead : (∑ e ∈ incident G a \ F.val, (if e = s(x,y) then (1 : ℝ) else 0)) =
          (if a = x then 1 else 0) + (if a = y then 1 else 0) := by
        rw [sum_ite_eq']
        by_cases hx : a = x
        · subst a
          simp [incident, hg, hf, h.ne]
        · simp [incident, hg, hf, Sym2.mem_iff, hx]
      rw [sum_sub_distrib, hhead, hs, Walk.length_cons, pow_succ]
      ring


end SnarkBounds
