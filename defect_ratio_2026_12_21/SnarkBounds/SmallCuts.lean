module

public import SnarkBounds.SmallCuts.Counting
public import SnarkBounds.SmallCuts.CycleRestrict
public import SnarkBounds.SmallCuts.Opposite
public import SnarkBounds.SmallCuts.StripBoundary
public import SnarkBounds.SmallCuts.StripExistence
public import SnarkBounds.SmallCuts.StripIndices

@[expose] public section

/-!
# Small cuts in circular compositions

Small cuts lemma (`lem:composition-cuts`) of `defect_ratio.tex`. Orient a small cut so
that every intact block is on the opposite side. A cycle on the chosen
side must stay within one maximal strip of split blocks. The boundary
of the chosen side within that strip injects into the original cut.
-/

open Finset SimpleGraph Fin.NatCast

namespace SnarkBounds

variable {V : Type*} [Fintype V] [DecidableEq V]
variable {G : SimpleGraph V} [DecidableRel G.Adj] {n m k : ℕ}

private theorem smallCut_side_without_intact_is_acyclic
    (D : SmallCutComposition G n m) (S : Finset V) (base : Fin (n + 1))
    (hbase : base ∉ D.splitBlocks S)
    (hside : ∀ v ∈ S, D.blockOf v ∈ D.splitBlocks S)
    (hsmall : (G.edgeBoundary S).card < k)
    (hsplit : (D.splitBlocks S).card ≤ (k - 1) / 2)
    (hstrip : ∀ (start : Fin (n + 1)) (len : ℕ), 0 < len → len ≤ (k - 1) / 2 →
      ∀ X : Finset V, X ⊆ D.stripVertices start len → G.cyclicShore X →
        k ≤ (D.stripBoundary start len X).card) :
    ¬ G.cyclicShore S := by
  classical
  intro hcyclic
  unfold cyclicShore IsAcyclic at hcyclic
  push Not at hcyclic
  obtain ⟨v, p, hp⟩ := hcyclic
  obtain ⟨start, len, hpos, hlen, hproper, hv, _, hleft, hright⟩ :=
    smallCut_exists_split_strip (D.splitBlocks S) base (D.blockOf v.val) hbase
      (hside v.val v.property)
  let H := D.stripVertices start len
  have hno_exit : ∀ ⦃u w : V⦄, u ∈ S → u ∈ H → w ∈ S → G.Adj u w → w ∈ H := by
    intro u w _ hu hw h
    by_contra hwH
    have hu' := (D.mem_stripVertices start len u).mp hu
    have hw' := fun hwInside => hwH ((D.mem_stripVertices start len w).mpr hwInside)
    rcases D.adjacent_blocks h with hsame | hneighbor
    · exact hw' (by rwa [← hsame])
    · rcases smallCut_strip_exit start (D.blockOf u) (D.blockOf w)
        hproper hu' hw' hneighbor with hL | hR
      · exact hleft (hL ▸ hside w hw)
      · have hlenCast : (len : Fin (n + 1)) = ⟨len, hproper⟩ :=
          Fin.ext (Fin.val_cast_of_lt hproper)
        rw [← hlenCast] at hR
        exact hright (hR ▸ hside w hw)
  have hcycle := smallCut_cyclicShore_inter G S H p hp
    ((D.mem_stripVertices start len v.val).mpr hv) hno_exit
  have hcross : ∀ a b, G.Adj a b → a ∈ S ∩ H → b ∉ S ∩ H → a ∈ S ∧ b ∉ S := by
    intro a b hab ha hb
    obtain ⟨haS, haH⟩ := mem_inter.mp ha
    exact ⟨haS, fun hbS => hb (mem_inter.mpr ⟨hbS, hno_exit haS haH hbS hab⟩)⟩
  have hboundary : G.edgeBoundary (S ∩ H) ⊆ G.edgeBoundary S := by
    intro e he
    obtain ⟨a, b, rfl⟩ := Sym2.exists.mp ⟨e, rfl⟩
    rw [pair_mem_boundary_iff_adj] at he ⊢
    rcases he with ⟨hab, ⟨ha, hb⟩ | ⟨hb, ha⟩⟩
    · exact ⟨hab, Or.inl (hcross a b hab ha hb)⟩
    · exact ⟨hab, Or.inr (hcross b a hab.symm hb ha)⟩
  have hlarge := hstrip start len hpos (hlen.trans hsplit) (S ∩ H)
    inter_subset_right hcycle
  rw [D.stripBoundary_eq start len (S ∩ H) inter_subset_right] at hlarge
  exact (not_lt_of_ge (hlarge.trans (card_le_card hboundary))) hsmall

/-- **Small cuts** (`lem:composition-cuts` of `defect_ratio.tex`). A circular composition of more than
`(k - 1) / 2` connected bridgeless blocks with `m` edges at each junction
and `m` disjoint connector paths in each block is cyclically
`k`-edge-connected, provided `k ≤ 2*m` and all cyclic vertex sets
in strips of length at most `(k - 1) / 2` have boundary at least `k`.
For a vertex set contained in a strip, its induced graph is the same
in that strip and in the ambient graph. -/
theorem smallCut_cyclicallyAtLeast
    (D : SmallCutComposition G n m) (P : SmallCutConnectorPaths D)
    (hconn : ∀ i, (D.blockGraph i).Connected)
    (hbridge : ∀ i, (D.blockGraph i).IsBridgeless)
    (_hk : 0 < k) (hkm : k ≤ 2 * m) (hn : (k - 1) / 2 < n + 1)
    (hstrip : ∀ (start : Fin (n + 1)) (len : ℕ), 0 < len → len ≤ (k - 1) / 2 →
      ∀ S : Finset V, S ⊆ D.stripVertices start len → G.cyclicShore S →
        k ≤ (D.stripBoundary start len S).card) :
    G.CyclicallyAtLeast k := by
  classical
  intro S hS
  by_contra! hsmall
  have hcount := D.two_mul_splitBlocks_le_boundary S hconn hbridge
  have hsplit : (D.splitBlocks S).card ≤ (k - 1) / 2 := by omega
  have hproper : (D.splitBlocks S).card < (univ : Finset (Fin (n + 1))).card := by
    simpa using hsplit.trans_lt hn
  obtain ⟨base, _, hbase⟩ := Finset.exists_mem_notMem_of_card_lt_card hproper
  rcases D.intact_in_or_out S base hbase with hin | hout
  · let T := univ \ S
    have hT : D.splitBlocks T = D.splitBlocks S := D.splitBlocks_compl S
    have hside : ∀ v ∈ T, D.blockOf v ∈ D.splitBlocks T := by
      intro v hv
      by_contra hnSplit
      have hvS : v ∉ S := (mem_sdiff.mp hv).2
      rw [hT] at hnSplit
      rcases D.intact_in_or_out S (D.blockOf v) hnSplit with hvIn | hvOut
      · exact hvS (hvIn v rfl)
      · have hh := smallCut_opposite_intact_le_boundary D P S hvOut hin
        omega
    have hsmallT : (G.edgeBoundary T).card < k := by
      simpa only [T, G.edgeBoundary_compl] using hsmall
    apply smallCut_side_without_intact_is_acyclic D T base _ hside hsmallT _ hstrip hS.2.2.2
    · simpa only [hT] using hbase
    · simpa only [hT] using hsplit
  · have hside : ∀ v ∈ S, D.blockOf v ∈ D.splitBlocks S := by
      intro v hv
      by_contra hnSplit
      rcases D.intact_in_or_out S (D.blockOf v) hnSplit with hvIn | hvOut
      · have hh := smallCut_opposite_intact_le_boundary D P S hout hvIn
        omega
      · exact hvOut v rfl hv
    exact smallCut_side_without_intact_is_acyclic D S base hbase hside hsmall hsplit
      hstrip hS.2.2.1

end SnarkBounds
