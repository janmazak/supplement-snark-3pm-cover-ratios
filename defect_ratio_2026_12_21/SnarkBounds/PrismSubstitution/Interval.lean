module

public import SnarkBounds.GraphProperties
public import SnarkBounds.PrismSubstitution.Additivity
public import SnarkBounds.PrismSubstitution.Construction
public import SnarkBounds.PrismSubstitution.Cyclic
public import SnarkBounds.PrismSubstitution.Degree
public import SnarkBounds.PrismSubstitution.Prism
public import SnarkBounds.PrismSubstitution.Seeds
public import Cubic.EdgeConnectivity
public import Mathlib.Tactic.Ring

@[expose] public section

open Finset SimpleGraph

namespace SnarkBounds.PrismSubstitution

private theorem maxCovered_le_edges {W : Type*} [Fintype W] [DecidableEq W]
    (H : SimpleGraph W) [DecidableRel H.Adj] : maxCovered H 3 ≤ H.edgeFinset.card := by
  unfold maxCovered
  apply Finset.sup_le
  intro M _
  apply Finset.card_le_card
  intro e he
  obtain ⟨j, _, hj⟩ := Finset.mem_biUnion.mp he
  exact (M j).property.1 hj

private theorem interpolation_parameters (p q E u F N : ℕ) (hpq : p < q)
    (h : q * u ≤ p * E) (hF : 2 ≤ F) :
    ∃ a b : ℕ, 2 ≤ a ∧ N < a ∧
      (q - p) * (2 * (a * E + b * F)) = q * (2 * a * (E - u)) := by
  let a₀ := F * (q - p)
  let b₀ := q * (E - u) - (q - p) * E
  have hsub : (q - p) * E ≤ q * (E - u) := by
    rw [Nat.sub_mul, Nat.mul_sub_left_distrib]
    exact Nat.sub_le_sub_left h _
  have hsum : (q - p) * E + b₀ = q * (E - u) := by
    dsimp [b₀]
    omega
  let scale := N + 1
  have ha₀ : 2 ≤ a₀ := by
    have := Nat.mul_le_mul_left F (show 1 ≤ q - p by omega)
    dsimp [a₀]
    omega
  have hscale := Nat.mul_le_mul_left scale ha₀
  let a := scale * a₀
  let b := scale * b₀
  refine ⟨a, b, by dsimp [a, scale] at *; omega, by dsimp [a, scale] at *; omega, ?_⟩
  have hbase : a₀ * E + b₀ * F = F * q * (E - u) := by
    calc
      _ = F * ((q - p) * E + b₀) := by dsimp [a₀]; ring
      _ = _ := by rw [hsum, Nat.mul_assoc]
  calc
    (q - p) * (2 * (a * E + b * F)) = (q - p) * (2 * scale * (a₀ * E + b₀ * F)) := by
      dsimp [a, b]
      ring
    _ = q * (2 * a * (E - u)) := by rw [hbase]; dsimp [a, a₀]; ring

/-! Both types of pieces are indexed separately so that each edge count
can be evaluated as a sum of constant contributions. -/

abbrev mixedTypes (W Z : Type) {a b : ℕ} : Fin (2 * a) ⊕ Fin (2 * b) → Type :=
  fun | .inl _ => W | .inr _ => Z

abbrev mixedGraphs {W Z : Type} {a b : ℕ} (B : SimpleGraph W) (C : SimpleGraph Z) :
    (i : Fin (2 * a) ⊕ Fin (2 * b)) → SimpleGraph (mixedTypes W Z i) :=
  fun | .inl _ => B | .inr _ => C

abbrev mixedDeleted {W Z : Type} {a b : ℕ} (v : W) (w : Z) :
    (i : Fin (2 * a) ⊕ Fin (2 * b)) → mixedTypes W Z i :=
  fun | .inl _ => v | .inr _ => w

/-- A realization by substitution in an even prism, keeping the data of
the pieces so that further properties of the realization can be proved. -/
def PrismIntervalRealization {W Z : Type} [Fintype W] [Fintype Z]
    [DecidableEq W] [DecidableEq Z] (B : SimpleGraph W) (C : SimpleGraph Z)
    (v : W) (w : Z) (p q N : ℕ) : Prop :=
  ∃ a b : ℕ, 2 ≤ a ∧
    let I := Fin (2 * a) ⊕ Fin (2 * b)
    let V : I → Type := mixedTypes W Z
    let d : (i : I) → V i := mixedDeleted v w
    let H : (i : I) → SimpleGraph (V i) := mixedGraphs B C
    letI : ∀ i, Fintype (V i) := fun
      | .inl _ => inferInstanceAs (Fintype W)
      | .inr _ => inferInstanceAs (Fintype Z)
    letI : ∀ i, DecidableEq (V i) := fun
      | .inl _ => inferInstanceAs (DecidableEq W)
      | .inr _ => inferInstanceAs (DecidableEq Z)
    ∃ (G : SimpleGraph (PrismSubstitutionVertex V d)) (adj : DecidableRel G.Adj)
      (D : PrismSubstitution H d G),
      letI := adj
      D.join = relabelJoin (finSumFinEquiv : I ≃ Fin (2 * a + 2 * b)) (prismJoin _) ∧
      N < Fintype.card (PrismSubstitutionVertex V d) ∧ G.IsCubic ∧
        G.CyclicallyExactly 3 ∧ CoverageRatioEq G p q

set_option maxHeartbeats 1500000 in
/-- The prism interpolation with specified deleted vertices and local triples. -/
theorem interpolation_with_triples {W Z : Type} [Fintype W] [DecidableEq W]
    [Fintype Z] [DecidableEq Z] (B : SimpleGraph W) (C : SimpleGraph Z)
    [DecidableRel B.Adj] [DecidableRel C.Adj] (hB : B.IsCubic) (hC : C.IsCubic)
    (hBcut : B.EdgeBoundaryAtLeast 3) (hCcut : C.EdgeBoundaryAtLeast 3)
    (v : W) (w : Z) (M : MatchingFamily B 3) (P : MatchingFamily C 3)
    (hopt : coveredBy B 3 M = maxCovered B 3)
    (hcover : ∀ e : B.edgeSet, v ∈ e.val → ∃ j, e.val ∈ (M j).val)
    (hPopt : coveredBy C 3 P = maxCovered C 3)
    (hPcover : ∀ e : C.edgeSet, w ∈ e.val → ∃ j, e.val ∈ (P j).val)
    (hzero : colouringDefect C = 0)
    (p q : ℕ) (hpq : p < q) (hlo : q * maxCovered B 3 ≤ p * B.edgeFinset.card)
    (N : ℕ) : PrismIntervalRealization B C v w p q N := by
  classical
  have hcardC : 2 ≤ C.edgeFinset.card := by
    have hle := C.degree_le_card_edgeFinset w
    rw [hC w] at hle
    omega
  obtain ⟨a, b, ha, haN, hbalance⟩ := interpolation_parameters p q B.edgeFinset.card
    (maxCovered B 3) C.edgeFinset.card N hpq hlo hcardC
  let h := 2 * a + 2 * b
  have hh : 4 ≤ h := by dsimp [h]; omega
  have heven : h % 2 = 0 := by dsimp [h]; omega
  let I := Fin (2 * a) ⊕ Fin (2 * b)
  let _ : Nonempty I := ⟨.inl ⟨0, by omega⟩⟩
  let V : I → Type := mixedTypes W Z
  let _ : ∀ i, Fintype (V i) := fun
    | .inl _ => inferInstanceAs (Fintype W)
    | .inr _ => inferInstanceAs (Fintype Z)
  let _ : ∀ i, DecidableEq (V i) := fun
    | .inl _ => inferInstanceAs (DecidableEq W)
    | .inr _ => inferInstanceAs (DecidableEq Z)
  let H : (i : I) → SimpleGraph (V i) := mixedGraphs B C
  let _ : ∀ i, DecidableRel (H i).Adj := fun
    | .inl _ => inferInstanceAs (DecidableRel B.Adj)
    | .inr _ => inferInstanceAs (DecidableRel C.Adj)
  let d : (i : I) → V i := mixedDeleted v w
  have hHC : ∀ i, (H i).IsCubic := fun | .inl _ => hB | .inr _ => hC
  have hHcut : ∀ i, (H i).EdgeBoundaryAtLeast 3 := fun
    | .inl _ => hBcut
    | .inr _ => hCcut
  let join := relabelJoin (finSumFinEquiv : I ≃ Fin h) (prismJoin h)
  have hHost := (prismJoin_threeEdgeConnected hh heven).relabel (finSumFinEquiv : I ≃ Fin h)
  let port (i : I) := portOfCubic (H i) (hHC i) (d i)
  let G := attachmentGraph (B := H) (d := d) join port
  let D : PrismSubstitution H d G := ofAttachments (B := H) (d := d) join port
    (attachmentImage_injective (B := H) (d := d) join port)
  have hCub : G.IsCubic := D.isCubic hHC
  have hI : Fintype.card I = h := by simp [I, h, Fintype.card_sum]
  have hCC : G.CyclicallyExactly 3 := D.cyclicallyExactly_three hHost hHC hHcut hCub (by omega)
  have hGopt (i : I) : ∃ T : MatchingFamily (H i) 3,
      coveredBy (H i) 3 T = maxCovered (H i) 3 ∧
        ∀ e : (H i).edgeSet, d i ∈ e.val → ∃ j, e.val ∈ (T j).val := by
    cases i with
    | inl i => exact ⟨M, hopt, hcover⟩
    | inr i => exact ⟨P, hPopt, hPcover⟩
  have hdef := D.colouringDefect_eq_sum hHC hGopt
  have hE := D.edgeCard_eq_sum
  have hdef' : colouringDefect G = 2 * a * colouringDefect B := by
    rw [hdef, Fintype.sum_sum_type]
    change (∑ _ : Fin (2 * a), colouringDefect B) +
      (∑ _ : Fin (2 * b), colouringDefect C) = _
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      hzero, mul_zero, add_zero]
    rfl
  have hE' : G.edgeFinset.card = 2 * (a * B.edgeFinset.card + b * C.edgeFinset.card) := by
    rw [hE, Fintype.sum_sum_type]
    change (∑ _ : Fin (2 * a), B.edgeFinset.card) +
      (∑ _ : Fin (2 * b), C.edgeFinset.card) = _
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    change (2 * a) * B.edgeFinset.card + (2 * b) * C.edgeFinset.card = _
    ring
  have hdefratio : (q - p) * G.edgeFinset.card = q * colouringDefect G := by
    rw [hE', hdef']
    exact hbalance
  have hcovered := congrArg (q * ·) (Nat.sub_add_cancel (maxCovered_le_edges G))
  change q * (colouringDefect G + maxCovered G 3) = q * G.edgeFinset.card at hcovered
  rw [Nat.mul_add, ← hdefratio] at hcovered
  have hsplit : (q - p) * G.edgeFinset.card + p * G.edgeFinset.card = q * G.edgeFinset.card := by
    rw [← Nat.add_mul, Nat.sub_add_cancel (Nat.le_of_lt hpq)]
  have hratio : q * maxCovered G 3 = p * G.edgeFinset.card := by omega
  choose T _ hports using hGopt
  let glueCover : ∀ i c, ∃ j, (D.portEdge i c).val ∈ (T i j).val :=
    fun i c => hports i (D.portEdge i c) (D.port i c).property
  refine ⟨a, b, ha, G, inferInstance, D, rfl, ?_, hCub, hCC, ⟨D.glue T glueCover 0, hratio⟩⟩
  change N < Fintype.card (PrismSubstitutionVertex V d)
  rw [Fintype.card_sum, hI]
  dsimp [h]
  omega

/-- Interpolation at cyclic connectivity 3 (`thm:cc3-interpolation` of `defect_ratio.tex`). A three-edge-connected cubic seed and a three-edge-connected
3-edge-colourable filler give the entire rational interval up to 1. -/
theorem cc3_interpolation {W Z : Type} [Fintype W] [DecidableEq W] [Nonempty W]
    [Fintype Z] [DecidableEq Z] [Nonempty Z] (B : SimpleGraph W) (C : SimpleGraph Z)
    [DecidableRel B.Adj] [DecidableRel C.Adj] (hB : B.IsCubic) (hC : C.IsCubic)
    (hBconn : B.IsEdgeConnected 3) (hCconn : C.IsEdgeConnected 3)
    (hColour : IsThreeEdgeColourable C)
    (p q : ℕ) (hpq : p < q) (hlo : q * maxCovered B 3 ≤ p * B.edgeFinset.card)
    (N : ℕ) : ∃ v w, PrismIntervalRealization B C v w p q N := by
  classical
  have hBcut := (SimpleGraph.edgeBoundaryAtLeast_iff_isEdgeConnected B 3).mpr hBconn
  have hCcut := (SimpleGraph.edgeBoundaryAtLeast_iff_isEdgeConnected C 3).mpr hCconn
  obtain ⟨v, M, hopt, hcover⟩ := exists_optimal_triple_covering_vertex B hB hBcut
  obtain ⟨P₁, P₂, P₃, hColour⟩ := hColour
  let P : MatchingFamily C 3 := ![P₁, P₂, P₃]
  have hfull : coveredBy C 3 P = C.edgeFinset.card := by
    rw [coveredBy_three_eq_card_union]
    exact congrArg Finset.card hColour
  have hmax : maxCovered C 3 = C.edgeFinset.card := by
    apply le_antisymm (maxCovered_le_edges C)
    simpa only [hfull] using coveredBy_le_maxCovered C 3 P
  let w : Z := Classical.choice inferInstance
  have hports (e : C.edgeSet) (_ : w ∈ e.val) : ∃ j, e.val ∈ (P j).val := by
    have he := SimpleGraph.mem_edgeFinset.mpr e.property
    rw [← hColour] at he
    rcases Finset.mem_union.mp he with he | he
    · rcases Finset.mem_union.mp he with he | he
      · exact ⟨0, he⟩
      · exact ⟨1, he⟩
    · exact ⟨2, he⟩
  exact ⟨v, w, interpolation_with_triples B C hB hC hBcut hCcut v w M P hopt hcover
    (hfull.trans hmax.symm) hports (by simp [colouringDefect, hmax]) p q hpq hlo N⟩

end SnarkBounds.PrismSubstitution
