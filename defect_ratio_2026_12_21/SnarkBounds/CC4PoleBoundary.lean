module

public import SnarkBounds.CC4PaperAdmissibility
public import SnarkBounds.CC4UniformGain
public import Cubic.Matching.ComponentCutParity

@[expose] public section

namespace SnarkBounds
open SimpleGraph Finset
open scoped Classical

/-- Count the dangling edges as well as the links when summing degrees. -/
theorem fourPole_degree_boundary_identity (Q : FourPole)
    (hcub : Q.IsCubicCompletion) (X : Finset Q.Vertex) :
    3 * X.card = 2 * (internalEdges Q.graph X).card + fourPolePaperBoundary Q X := by
  have heach (v) (_ : v ∈ X) :
      Q.graph.degree v + (if v ∈ Q.terminals then 1 else 0) = 3 := by
    rw [degree_eq_card_incident]
    have h := hcub v
    by_cases ht : v ∈ Q.terminals <;> simp [ht] at h ⊢ <;> omega
  have total := sum_congr rfl heach
  rw [sum_add_distrib, ← filter_card_eq_sum_ite X (fun v => v ∈ Q.terminals),
    filter_mem_eq_inter, sum_degree_eq_two_mul_internal_add_boundary,
    sum_const, smul_eq_mul] at total
  unfold fourPolePaperBoundary
  rw [mul_comm, ← total, add_assoc]

variable {V : Type*} [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]

/-- Every surviving internal link maps to a distinct internal edge of G.
Subtracting the two degree sums compares the two boundaries. -/
private theorem fourPole_compare_boundary (hC : IsCubic G) (Q : FourPole)
    (hcub : Q.IsCubicCompletion) (f : Q.graph →g G) (hf : Function.Injective f)
    (X : Finset Q.Vertex) :
    (edgeBoundary G (X.image f)).card ≤ fourPolePaperBoundary Q X := by
  have sub : (internalEdges Q.graph X).image (Sym2.map f) ⊆ internalEdges G (X.image f) := by
    intro e he
    obtain ⟨d, hd, rfl⟩ := mem_image.mp he
    obtain ⟨x, y, rfl⟩ := sym2_exists d
    obtain ⟨edge, inside⟩ := mem_filter.mp hd
    rw [Sym2.map_mk]
    refine mem_filter.mpr ⟨mem_edgeFinset.mpr (f.map_rel (show Q.graph.Adj x y from
      mem_edgeFinset.mp edge)), ?_⟩
    intro a ha
    rcases Sym2.mem_iff.mp ha with rfl | rfl
    · exact mem_image_of_mem f (inside x (by simp))
    · exact mem_image_of_mem f (inside y (by simp))
  have h := card_le_card sub
  rw [card_image_of_injective _ (Sym2.map.injective hf)] at h
  have hg := cubic_degree_sum G hC (X.image f)
  rw [card_image_of_injective _ hf] at hg
  have hq := fourPole_degree_boundary_identity Q hcub X
  omega

/-- Four-pole boundary lemma. Vertex deletion and edge cutting both leave an injective
homomorphism of the surviving links into the original cubic graph. The
proof applies to any such inclusion, with four distinct end-vertices. -/
theorem fourPole_boundary_of_subgraph (hC : IsCubic G) (hc : CyclicallyAtLeast G 4)
    (Q : FourPole) (hcub : Q.IsCubicCompletion) (hterm : Q.terminals.card = 4)
    (f : Q.graph →g G) (hf : Function.Injective f) : Q.HasPaperBoundaryBound := by
  intro X hx
  by_cases all : Q.terminals ⊆ X
  · rw [fourPolePaperBoundary, inter_eq_right.mpr all, hterm]
    omega
  obtain ⟨v, hvt, hv⟩ := Finset.not_subset.mp all
  by_cases small : (univ \ X).card ≤ 1
  · have eq : univ \ X = {v} := by
      exact eq_of_subset_of_card_le (singleton_subset_iff.mpr (mem_sdiff.mpr ⟨mem_univ _, hv⟩))
        (by simpa using small) |>.symm
    have d := hcub v
    simp only [hvt, ite_true] at d
    have cut : (edgeBoundary Q.graph X).card = 2 := by
      rw [← boundary_compl, eq, edgeBoundary_singleton_eq_incident]
      exact d
    have hs : Q.terminals \ X ⊆ univ \ X :=
      fun z hz => mem_sdiff.mpr ⟨mem_univ _, (mem_sdiff.mp hz).2⟩
    have ht := card_le_card hs
    have count := card_inter_add_card_sdiff Q.terminals X
    rw [inter_comm] at count
    unfold fourPolePaperBoundary
    omega
  have hsize : 2 ≤ (X.image f).card := by rw [card_image_of_injective _ hf]; exact hx
  have big : 2 ≤ (univ \ X.image f).card := by
    have sub : (univ \ X).image f ⊆ univ \ X.image f := by
      intro z hz
      obtain ⟨x, hx', rfl⟩ := mem_image.mp hz
      refine mem_sdiff.mpr ⟨mem_univ _, fun h => ?_⟩
      obtain ⟨y, hy, heq⟩ := mem_image.mp h
      exact (mem_sdiff.mp hx').2 (hf heq ▸ hy)
    have h := card_le_card sub
    rw [card_image_of_injective _ hf] at h
    omega
  apply le_trans _ (fourPole_compare_boundary G hC Q hcub f hf X)
  by_contra! h
  obtain ⟨a, ha | ha⟩ := cc4_cut_singleton_side G hC hc (X.image f)
    (card_pos.mp (by omega)) (card_pos.mp (by omega)) h
  · rw [ha, card_singleton] at hsize
    omega
  · rw [ha, card_singleton] at big
    omega

end SnarkBounds
