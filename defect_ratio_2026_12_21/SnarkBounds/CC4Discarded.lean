module

public import SnarkBounds.CC4UniformGain
public import SnarkBounds.CC4ComponentCuts

@[expose] public section

namespace SnarkBounds

open Finset

/-- Keep one edge from each non-diagonal class after identifying vertices
along a contraction. Every other edge, including all loops, is discarded. -/
theorem cc4_discarded_exists {V W : Type*} [DecidableEq V] [DecidableEq W]
    (F : Finset (Sym2 V)) (c : V → W) :
    let K := (F.image (Sym2.map c)).filter (fun k => ¬ k.IsDiag)
    ∃ D : Finset (Sym2 V), D ⊆ F ∧ D.card + K.card = F.card ∧
      (∀ e ∈ F, (Sym2.map c e).IsDiag → e ∈ D) ∧
      (∀ e ∈ F, ∀ e' ∈ F, e ≠ e' → Sym2.map c e = Sym2.map c e' → e ∈ D ∨ e' ∈ D) := by
  classical
  dsimp
  let K := (F.image (Sym2.map c)).filter (fun k => ¬ k.IsDiag)
  have hK : ∀ k ∈ K, ∃ e ∈ F, Sym2.map c e = k := by
    intro k hk
    obtain ⟨e, he, hek⟩ := mem_image.mp (mem_filter.mp hk).1
    exact ⟨e, he, hek⟩
  have hK' : ∀ k : ↥K, ∃ e ∈ F, Sym2.map c e = k.1 :=
    fun k => hK k.1 k.2
  choose r hr hmap using hK'
  let R := Finset.univ.image (fun k : ↥K => r k)
  let D := F \ R
  have hR : R ⊆ F := by
    intro e he
    obtain ⟨k, hk, rfl⟩ := mem_image.mp he
    exact hr k
  have hinj : Function.Injective (fun k : ↥K => r k) := by
    intro k k' heq
    apply Subtype.ext
    have hm := congrArg (Sym2.map c) heq
    rw [hmap k, hmap k'] at hm
    exact hm
  have hRcard : R.card = K.card := by
    dsimp [R]
    rw [card_image_of_injective _ hinj]
    simp
  refine ⟨D, sdiff_subset, ?_, ?_, ?_⟩
  · have hcard := card_sdiff_add_card_eq_card hR
    rw [hRcard] at hcard
    omega
  · intro e he hdiag
    by_contra hnot
    have heR : e ∈ R := by
      by_contra hR
      exact hnot (mem_sdiff.mpr ⟨he, hR⟩)
    obtain ⟨k, hk, rfl⟩ := mem_image.mp heR
    have hnd := (mem_filter.mp k.2).2
    rw [hmap k] at hdiag
    exact hnd hdiag
  · intro e he e' he' hne heq
    by_cases hnot : e ∈ D
    · exact Or.inl hnot
    · right
      by_contra hnot'
      have heR : e ∈ R := by
        by_contra hR
        exact hnot (mem_sdiff.mpr ⟨he, hR⟩)
      have he'R : e' ∈ R := by
        by_contra hR
        exact hnot' (mem_sdiff.mpr ⟨he', hR⟩)
      obtain ⟨k, hk, rfl⟩ := mem_image.mp heR
      obtain ⟨k', hk', he'eq⟩ := mem_image.mp he'R
      have hmk := hmap k
      have hmk' := hmap k'
      have hkEq : k.1 = k'.1 := by
        calc
          k.1 = Sym2.map c (r k) := hmk.symm
          _ = Sym2.map c e' := heq
          _ = Sym2.map c (r k') := by rw [he'eq]
          _ = k'.1 := hmk'
      have hkr : r k = r k' := by
        apply congrArg r
        exact Subtype.ext hkEq
      exact hne (hkr.trans he'eq)

open SimpleGraph Cubic.Matching
open scoped Classical

variable {V : Type*} [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]

/-- Number of edges discarded after contracting the components of the
complementary two-factor and keeping just one edge per nonloop class. -/
noncomputable def cc4DiscardCount (F : PerfectMatchingEdges G) : ℕ :=
  let c := (twoFactorGraph (G.edgeFinset \ F.val)).connectedComponentMk
  F.val.card - ((F.val.image (Sym2.map c)).filter (fun k => ¬ k.IsDiag)).card

/-- A choice of the discarded edges with the two properties used to count pentagons. -/
theorem cc4_discarded_edges (F : PerfectMatchingEdges G) :
    let c := (twoFactorGraph (G.edgeFinset \ F.val)).connectedComponentMk
    ∃ D : Finset (Sym2 V), D ⊆ F.val ∧ D.card = cc4DiscardCount G F ∧
      (∀ e ∈ F.val, (Sym2.map c e).IsDiag → e ∈ D) ∧
      (∀ e ∈ F.val, ∀ e' ∈ F.val, e ≠ e' → Sym2.map c e = Sym2.map c e' →
        e ∈ D ∨ e' ∈ D) := by
  let c := (twoFactorGraph (G.edgeFinset \ F.val)).connectedComponentMk
  obtain ⟨D, hsub, hcard, hl, hp⟩ := cc4_discarded_exists F.val c
  refine ⟨D, hsub, ?_, hl, hp⟩
  unfold cc4DiscardCount
  exact Nat.eq_sub_of_add_eq hcard

end SnarkBounds
