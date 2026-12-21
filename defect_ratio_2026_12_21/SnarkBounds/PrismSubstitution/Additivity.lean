module

public import SnarkBounds.Conjectures
public import SnarkBounds.PrismSubstitution.Count
public import SnarkBounds.PrismSubstitution.Glue
public import SnarkBounds.PrismSubstitution.Restrict

@[expose] public section

open Finset SimpleGraph

namespace SnarkBounds.PrismSubstitution

/-- Additivity of defect (`lem:cc3-additivity` of `defect_ratio.tex`). For each piece, an optimal triple that covers all edges incident
with the deleted vertex suffices for additivity of the colouring defect. -/
theorem colouringDefect_eq_sum {I : Type*} {V : I → Type*} [Fintype I] [DecidableEq I]
    [∀ i, Fintype (V i)] [∀ i, DecidableEq (V i)]
    {B : (i : I) → SimpleGraph (V i)} [∀ i, DecidableRel (B i).Adj]
    {d : (i : I) → V i} {G : SimpleGraph (PrismSubstitutionVertex V d)}
    [DecidableRel G.Adj] (D : PrismSubstitution B d G)
    (hB : ∀ i, (B i).IsCubic)
    (hopt : ∀ i, ∃ M : MatchingFamily (B i) 3, coveredBy (B i) 3 M = maxCovered (B i) 3 ∧
      ∀ e : (B i).edgeSet, d i ∈ e.val → ∃ j, e.val ∈ (M j).val) :
    colouringDefect G = ∑ i, colouringDefect (B i) := by
  classical
  choose localTrips hbest hports using hopt
  have hcover : ∀ i c, ∃ j, (D.portEdge i c).val ∈ (localTrips i j).val :=
    fun i c => hports i (D.portEdge i c) (D.port i c).property
  let glued : MatchingFamily G 3 := D.glue localTrips hcover
  have hglued := D.uncovered_eq_sum glued localTrips (D.mem_glue_union localTrips hcover)
  apply le_antisymm
  · calc
      colouringDefect G ≤ G.edgeFinset.card - coveredBy G 3 glued :=
        Nat.sub_le_sub_left (coveredBy_le_maxCovered G 3 glued) _
      _ = ∑ i, colouringDefect (B i) := by simpa [hbest, colouringDefect] using hglued
  · have hexists : (univ : Finset (MatchingFamily G 3)).Nonempty := ⟨glued, mem_univ _⟩
    obtain ⟨M, _, hM⟩ := Finset.exists_mem_eq_sup univ hexists (coveredBy G 3)
    let N (i : I) : MatchingFamily (B i) 3 := fun j => D.restrict hB (M j) i
    have hrestricted := D.uncovered_eq_sum M N (fun i e => by
      simp only [N, D.mem_restrict hB])
    unfold colouringDefect
    change maxCovered G 3 = coveredBy G 3 M at hM
    rw [hM, hrestricted]
    exact Finset.sum_le_sum fun i _ =>
      Nat.sub_le_sub_left (coveredBy_le_maxCovered (B i) 3 (N i)) _

end SnarkBounds.PrismSubstitution
