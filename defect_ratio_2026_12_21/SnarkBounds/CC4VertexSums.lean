module

public import SnarkBounds.CC4CutWeights

@[expose] public section

namespace SnarkBounds

open Finset SimpleGraph

variable {V : Type*} [Fintype V] [DecidableEq V]

lemma cc4_incident_matching (G : SimpleGraph V) [DecidableRel G.Adj]
    (F : Cubic.Matching.PerfectMatchingEdges G) (v : V) :
    (incident G v ∩ F.val).card = 1 := by
  have he : incident G v ∩ F.val = F.val.filter (fun e => v ∈ e) := by
    ext e
    simp only [mem_inter, mem_incident, mem_filter]
    exact ⟨fun h => ⟨h.2, h.1.2⟩, fun h => ⟨⟨F.property.1 h.1, h.2⟩, h.1⟩⟩
  rw [he, F.property.2 v]

lemma cc4_incident_missing (G : SimpleGraph V) [DecidableRel G.Adj]
    (hC : IsCubic G) (F : Cubic.Matching.PerfectMatchingEdges G) (v : V) :
    (incident G v \ F.val).card = 2 := by
  have hi := card_sdiff_add_card_inter (incident G v) F.val
  rw [cc4_incident_matching G F v] at hi
  have hc : (incident G v).card = 3 := by simp [hC v]
  omega

theorem cc4X2_le_one_on_edges (G : SimpleGraph V) [DecidableRel G.Adj]
    (F : Finset (Sym2 V)) (h : Sym2 V → ℝ)
    (hh : ∀ e ∈ G.edgeFinset, |h e| ≤ 1) (e : Sym2 V) (he : e ∈ G.edgeFinset) :
    cc4X2 G F h e ≤ 1 := by
  have hlo := (abs_le.mp (hh e he)).1
  have hhi := (abs_le.mp (hh e he)).2
  by_cases hf : e ∈ F <;> simp [cc4X2, he, hf] <;> norm_num <;> nlinarith

theorem cc4X3_le_one_on_edges (G : SimpleGraph V) [DecidableRel G.Adj]
    (F M : Finset (Sym2 V)) (h : Sym2 V → ℝ)
    (hh : ∀ e ∈ G.edgeFinset, |h e| ≤ 1) (e : Sym2 V) (he : e ∈ G.edgeFinset) :
    cc4X3 G F M h e ≤ 1 := by
  have hlo := (abs_le.mp (hh e he)).1
  have hhi := (abs_le.mp (hh e he)).2
  by_cases hf : e ∈ F <;> by_cases hm : e ∈ M <;>
    simp [cc4X3, he, hf, hm] <;> norm_num <;> nlinarith

lemma cc4X2_vertex_sum (G : SimpleGraph V) [DecidableRel G.Adj]
    (hC : IsCubic G) (F : Cubic.Matching.PerfectMatchingEdges G)
    (h : Sym2 V → ℝ) (ha : cc4Admissible G F.val h) (v : V) :
    ∑ e ∈ incident G v, cc4X2 G F.val h e = 1 := by
  rw [cc4X2_cut_sum G _ (incident G v) h (filter_subset _ _), ha.1 v, cc4_incident_missing G hC F v]
  norm_num [hC v]

lemma cc4X3_vertex_sum (G : SimpleGraph V) [DecidableRel G.Adj]
    (hC : IsCubic G) (F M : Cubic.Matching.PerfectMatchingEdges G)
    (h : Sym2 V → ℝ) (ha : cc4Admissible G F.val h) (v : V) :
    ∑ e ∈ incident G v, cc4X3 G F.val M.val h e = 1 := by
  rw [cc4X3_cut_sum G _ _ (incident G v) h (filter_subset _ _), ha.1 v, cc4_incident_missing G hC F v,
    cc4_incident_missing G hC M v]
  norm_num [hC v]

end SnarkBounds
