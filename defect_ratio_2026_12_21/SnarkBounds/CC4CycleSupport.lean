module

public import SnarkBounds.CC4TrailSigns

@[expose] public section

namespace SnarkBounds
open Finset SimpleGraph Cubic.Matching
open scoped Classical

variable {V : Type*} [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj] (F : PerfectMatchingEdges G)

/-- Traverse a component from the prescribed vertex, using every factor
edge incident with the component and counting its vertices exactly once. -/
theorem cc4_component_cycle (hC : IsCubic G)
    (C : (twoFactorGraph (G.edgeFinset \ F.val)).ConnectedComponent)
    (u : V) (hu : u ∈ C.supp) :
    ∃ p : (twoFactorGraph (G.edgeFinset \ F.val)).Walk u u, p.IsCycle ∧
      p.length = C.supp.ncard ∧ ∀ v ∈ C.supp, ∀ e ∈ incident G v \ F.val, e ∈ p.edges := by
  let H := twoFactorGraph (G.edgeFinset \ F.val)
  have hcycles : H.IsCycles := by
    intro v _
    have hdeg : H.degree v = 2 := cc4_factor_degree G hC F v
    simpa only [SimpleGraph.ncard_neighborSet] using hdeg
  have hne : (H.neighborSet u).Nonempty := by
    apply (SimpleGraph.degree_pos_iff_nonempty).mp
    rw [cc4_factor_degree G hC F]
    norm_num
  obtain ⟨p, hp, hverts⟩ :=
    hcycles.exists_cycle_toSubgraph_verts_eq_connectedComponentSupp hu hne
  refine ⟨p, hp, ?_, ?_⟩
  · have eq : C.supp.toFinset = p.support.tail.toFinset := by
      ext v
      rw [Set.mem_toFinset, ← hverts, Walk.mem_verts_toSubgraph, List.mem_toFinset]
      have h := p.end_mem_tail_support hp.not_nil
      conv_lhs => rw [← p.cons_tail_support, List.mem_cons]
      exact ⟨fun hv => hv.elim (fun he => he.symm ▸ h) id, Or.inr⟩
    rw [Set.ncard_eq_toFinset_card', eq, List.toFinset_card_of_nodup hp.support_nodup,
      List.length_tail, Walk.length_support, Nat.add_sub_cancel]
  · intro v hv e he
    obtain ⟨hi, hf⟩ := mem_sdiff.mp he
    obtain ⟨hg, hv'⟩ := mem_filter.mp hi
    have hh : e ∈ H.edgeFinset := by
      rw [cc4_factor_edges G F]
      exact mem_sdiff.mpr ⟨hg, hf⟩
    have hadj (w) (ha : H.Adj v w) : s(v,w) ∈ p.edges := by
      have hvp : v ∈ p.toSubgraph.verts := hverts.symm ▸ hv
      exact Walk.adj_toSubgraph_iff_mem_edges.mp
        ((hp.adj_toSubgraph_iff_of_isCycles hcycles hvp w).mpr ha)
    obtain ⟨a, b, rfl⟩ := sym2_exists e
    rcases Sym2.mem_iff.mp hv' with rfl | rfl
    · exact hadj _ (mem_edgeFinset.mp hh)
    · rw [Sym2.eq_swap] at hh ⊢
      exact hadj _ (mem_edgeFinset.mp hh)

/-- On an even cycle the final sign cancels the first. On an odd cycle
they agree at the marked vertex, so halve all the signs on that cycle. -/
theorem cc4_cycle_steps (hC : IsCubic G) : CC4CycleSteps G F := by
  constructor
  · intro C heven
    obtain ⟨u, hu⟩ := C.nonempty_supp
    obtain ⟨p, hp, hl, hall⟩ := cc4_component_cycle G F hC C u hu
    obtain ⟨w, hw, hs⟩ := cc4_trail_signs G F p hp.edges_nodup
    refine ⟨w, fun v hv => ⟨?_, fun e he => ?_⟩⟩
    · rw [hs, hl, heven.neg_one_pow, one_mul, sub_self]
    · rw [hw, ite_eq_left (hall v hv e he)]
  · intro C hodd u hu
    obtain ⟨p, hp, hl, hall⟩ := cc4_component_cycle G F hC C u hu
    obtain ⟨w, hw, hs⟩ := cc4_trail_signs G F p hp.edges_nodup
    refine ⟨fun e => w e / 2, fun v hv => ⟨?_, fun e he => ?_⟩⟩
    · simp only [div_eq_mul_inv, ← sum_mul, hs, hl, hodd.neg_one_pow]
      ring
    · rw [abs_div, hw, ite_eq_left (hall v hv e he), abs_of_pos (by norm_num : (0 : ℝ) < 2)]

/-- The alternating weighting lemma, with both single-cycle sign assignments constructed. -/
theorem cc4_alternating_weighting (hC : IsCubic G) :
    ∃ h : Sym2 V → ℝ, cc4Admissible G F.val h ∧
      ((cc4EvenVertices G F).card : ℝ) + (cc4OddLinks G F).card / 4 ≤
        ∑ e ∈ G.edgeFinset \ F.val, h e ^ 2 :=
  cc4_alternating_of_cycle_steps G F hC (cc4_cycle_steps G F hC)

end SnarkBounds
