module

public import SnarkBounds.FourPoleClosure

@[expose] public section


namespace SnarkBounds

open SimpleGraph Finset

universe u v

/-!
## Exact admissible closure (`lem:closure`)

The cut-admissible closure of `lem:distance-closure` already supplies
simplicity, cubicity, girth at least five, and cyclic four-connectivity once
the two-junction cycle condition is known.  The transfer below discharges that
condition from the stronger `AdmissibleFourPole` hypothesis: an admissible
pole has pairwise nonadjacent terminals, so a short cycle using exactly two
junction edges would force two adjacent terminals.
-/

/-- Every endpoint of an attachment edge is a terminal of its own pole. -/
lemma fourPoleJunction_mem_terminals_proved {Letter : Type v} (Q : Letter -> FourPole)
    {n : Nat} [NeZero n] (W : Fin n -> Letter)
    {u v : FourPoleWordVertex Q W}
    (h : s(u, v) ∈ fourPoleJunctionEdges Q W) :
    u.2 ∈ (Q (W u.1)).terminals ∧ v.2 ∈ (Q (W v.1)).terminals := by
  simp only [fourPoleJunctionEdges, Finset.mem_biUnion, Finset.mem_univ,
    true_and, fourPoleJunction, Finset.mem_image] at h
  obtain ⟨i, lane, h⟩ := h
  rw [Sym2.eq_iff] at h
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · subst h1; subst h2
    exact ⟨by simp [FourPole.terminals], by simp [FourPole.terminals]⟩
  · subst h1; subst h2
    exact ⟨by simp [FourPole.terminals], by simp [FourPole.terminals]⟩

/-- Two vertices in the same fiber that are adjacent in the circular
composition are adjacent in their common pole.  This isolates the local
readback used by the short-cycle argument. -/
lemma fourPoleCircularGraph_adj_local_proved {Letter : Type v} (Q : Letter -> FourPole)
    {n : Nat} [NeZero n] (W : Fin n -> Letter) (hn2 : 2 <= n)
    {i : Fin n} {a b : (Q (W i)).Vertex}
    (hab : (fourPoleCircularGraph Q W).Adj
      (⟨i, a⟩ : FourPoleWordVertex Q W) ⟨i, b⟩) :
    (Q (W i)).graph.Adj a b := by
  change (SimpleGraph.fromRel (fourPoleCircularRel Q W)).Adj ⟨i, a⟩ ⟨i, b⟩ at hab
  rw [SimpleGraph.fromRel_adj] at hab
  have hno : ∀ {a b : (Q (W i)).Vertex},
      fourPoleJunctionRel Q W (⟨i, a⟩ : FourPoleWordVertex Q W) ⟨i, b⟩ -> False := by
    intro a b hr
    rcases hr with ⟨j, lane, hj | hj⟩
    · rcases hj with ⟨h1, h2⟩
      have h1' := congrArg (fun w : FourPoleWordVertex Q W => w.1) h1
      have h2' := congrArg (fun w : FourPoleWordVertex Q W => w.1) h2
      exact (finNext_ne_self_of_two_le hn2 j) (h2'.symm.trans h1')
    · rcases hj with ⟨h1, h2⟩
      have h1' := congrArg (fun w : FourPoleWordVertex Q W => w.1) h1
      have h2' := congrArg (fun w : FourPoleWordVertex Q W => w.1) h2
      exact (finNext_ne_self_of_two_le hn2 j) (h2'.symm.trans h1')
  rcases hab.2 with hr | hr
  · rcases hr with hr | hr
    · rcases hr with ⟨h, ha⟩
      simpa only [PSigma.mk.injEq, heq_eq_eq, true_and] using ha
    · exact (hno hr).elim
  · rcases hr with hr | hr
    · rcases hr with ⟨h, ha⟩
      have hab' : (Q (W i)).graph.Adj b a := by
        simpa only [PSigma.mk.injEq, heq_eq_eq, true_and] using ha
      exact hab'.symm
    · exact (hno hr).elim

/-- The exact two-junction cycle condition follows from well-formedness and
pairwise nonadjacent terminals: a cycle of length three or four using exactly two
attachment edges would contain two distinct adjacent terminals of a single pole. -/
theorem twoJunctionCycleCondition_of_nonadj
    {Letter : Type v} (Q : Letter -> FourPole)
    {n : Nat} [NeZero n] (W : Fin n -> Letter) (hn2 : 2 <= n)
    (hwell : ∀ i, (Q (W i)).IsWellFormed)
    (hnonadj : ∀ i, ∀ x ∈ (Q (W i)).terminals, ∀ y ∈ (Q (W i)).terminals,
      x ≠ y → ¬ (Q (W i)).graph.Adj x y) :
    FourPoleTwoJunctionCycleCondition Q W := by
  intro z p hp h2
  by_contra hlt
  push Not at hlt
  have hlen3 := hp.three_le_length
  have hlen34 : p.length = 3 ∨ p.length = 4 := by omega
  rcases hlen34 with h3 | h4
  · -- Length three: every pair of consecutive edges is an attachment pair.
    obtain ⟨v1, v2, hadj1, hadj2, hadj3, rfl⟩ := matchWalk3 p h3
    have hnodup : [v1, v2, z].Nodup := by
      simpa [Walk.support_cons] using hp.2
    have hnd := List.nodup_cons.mp hnodup
    have hv1v2 : v1 ≠ v2 := fun hh => hnd.1 (by simp [hh])
    have hv1z : v1 ≠ z := fun hh => hnd.1 (by simp [hh])
    have hv2z : v2 ≠ z := by
      have htail : [v2, z].Nodup := hnd.2
      exact fun hh => (List.nodup_cons.mp htail).1 (by simp [hh])
    by_cases hj1 : s(z, v1) ∈ fourPoleJunctionEdges Q W
    · by_cases hj2 : s(v1, v2) ∈ fourPoleJunctionEdges Q W
      · exact hv2z (fourPoleWalk_no_consecutive_junction Q W hwell hadj1 hadj2 hj1 hj2).symm
      · by_cases hj3 : s(v2, z) ∈ fourPoleJunctionEdges Q W
        · exact hv1v2 (fourPoleWalk_no_consecutive_junction Q W hwell hadj3 hadj1 hj3 hj1).symm
        · simp [hj1, hj2, hj3] at h2
    · by_cases hj2 : s(v1, v2) ∈ fourPoleJunctionEdges Q W
      · by_cases hj3 : s(v2, z) ∈ fourPoleJunctionEdges Q W
        · exact hv1z (fourPoleWalk_no_consecutive_junction Q W hwell hadj2 hadj3 hj2 hj3)
        · simp [hj1, hj2, hj3] at h2
      · by_cases hj3 : s(v2, z) ∈ fourPoleJunctionEdges Q W
        · simp [hj1, hj2, hj3] at h2
        · simp [hj1, hj2, hj3] at h2
  · -- Length four: the two attachment edges must be opposite, and the
    -- internal edge between their endpoints joins two terminals of one pole.
    obtain ⟨v1, v2, v3, hadj1, hadj2, hadj3, hadj4, rfl⟩ := matchWalk4 p h4
    have hnodup : [v1, v2, v3, z].Nodup := by
      simpa [Walk.support_cons] using hp.2
    have hnd1 := List.nodup_cons.mp hnodup
    have hnd2 := List.nodup_cons.mp hnd1.2
    have hnd3 := List.nodup_cons.mp hnd2.2
    have hv1v2 : v1 ≠ v2 := fun hh => hnd1.1 (by simp [hh])
    have hv1v3 : v1 ≠ v3 := fun hh => hnd1.1 (by simp [hh])
    have hv1z : v1 ≠ z := fun hh => hnd1.1 (by simp [hh])
    have hv2v3 : v2 ≠ v3 := fun hh => hnd2.1 (by simp [hh])
    have hv2z : v2 ≠ z := fun hh => hnd2.1 (by simp [hh])
    have hv3z : v3 ≠ z := fun hh => hnd3.1 (by simp [hh])
    by_cases hj1 : s(z, v1) ∈ fourPoleJunctionEdges Q W
    · by_cases hj2 : s(v1, v2) ∈ fourPoleJunctionEdges Q W
      · exact hv2z (fourPoleWalk_no_consecutive_junction Q W hwell hadj1 hadj2 hj1 hj2).symm
      · by_cases hj3 : s(v2, v3) ∈ fourPoleJunctionEdges Q W
        · by_cases hj4 : s(v3, z) ∈ fourPoleJunctionEdges Q W
          · exact hv2z (fourPoleWalk_no_consecutive_junction Q W hwell hadj3 hadj4 hj3 hj4)
          · -- attachment edges at `z v1` and `v2 v3`, internal edge `v1 v2`
            obtain ⟨i0, a0⟩ := z
            obtain ⟨i1, a1⟩ := v1
            obtain ⟨i2, a2⟩ := v2
            obtain ⟨i3, a3⟩ := v3
            have h12eq : i1 = i2 := by
              rcases fourPole_edge_cases Q W hn2 hadj2 with hjj | heq
              · exact False.elim (hj2 hjj)
              · exact heq
            subst i2
            have hadjloc : (Q (W i1)).graph.Adj a1 a2 :=
              fourPoleCircularGraph_adj_local_proved Q W hn2 hadj2
            have ht1 : a1 ∈ (Q (W i1)).terminals :=
              (fourPoleJunction_mem_terminals_proved Q W hj1).2
            have ht2 : a2 ∈ (Q (W i1)).terminals :=
              (fourPoleJunction_mem_terminals_proved Q W hj3).1
            have hne : a1 ≠ a2 := fun hh => hv1v2 (by cases hh; rfl)
            exact hnonadj i1 a1 ht1 a2 ht2 hne hadjloc
        · by_cases hj4 : s(v3, z) ∈ fourPoleJunctionEdges Q W
          · exact hv1v3 (fourPoleWalk_no_consecutive_junction Q W hwell hadj4 hadj1 hj4 hj1).symm
          · simp [hj1, hj2, hj3, hj4] at h2
    · by_cases hj2 : s(v1, v2) ∈ fourPoleJunctionEdges Q W
      · by_cases hj3 : s(v2, v3) ∈ fourPoleJunctionEdges Q W
        · exact hv1v3 (fourPoleWalk_no_consecutive_junction Q W hwell hadj2 hadj3 hj2 hj3)
        · by_cases hj4 : s(v3, z) ∈ fourPoleJunctionEdges Q W
          · -- attachment edges at `v1 v2` and `v3 z`, internal edge `z v1`
            obtain ⟨i0, a0⟩ := z
            obtain ⟨i1, a1⟩ := v1
            obtain ⟨i2, a2⟩ := v2
            obtain ⟨i3, a3⟩ := v3
            have h01eq : i0 = i1 := by
              rcases fourPole_edge_cases Q W hn2 hadj1 with hjj | heq
              · exact False.elim (hj1 hjj)
              · exact heq
            subst i1
            have hadjloc : (Q (W i0)).graph.Adj a0 a1 :=
              fourPoleCircularGraph_adj_local_proved Q W hn2 hadj1
            have ht1 : a1 ∈ (Q (W i0)).terminals :=
              (fourPoleJunction_mem_terminals_proved Q W hj2).1
            have ht0 : a0 ∈ (Q (W i0)).terminals :=
              (fourPoleJunction_mem_terminals_proved Q W hj4).2
            have hne : a0 ≠ a1 := fun hh => hv1z (by cases hh; rfl)
            exact hnonadj i0 a0 ht0 a1 ht1 hne hadjloc
          · simp [hj1, hj2, hj3, hj4] at h2
      · by_cases hj3 : s(v2, v3) ∈ fourPoleJunctionEdges Q W
        · by_cases hj4 : s(v3, z) ∈ fourPoleJunctionEdges Q W
          · exact hv2z (fourPoleWalk_no_consecutive_junction Q W hwell hadj3 hadj4 hj3 hj4)
          · simp [hj1, hj2, hj3, hj4] at h2
        · by_cases hj4 : s(v3, z) ∈ fourPoleJunctionEdges Q W
          · simp [hj1, hj2, hj3, hj4] at h2
          · simp [hj1, hj2, hj3, hj4] at h2

/-- The exact two-junction cycle condition follows from admissibility: a
cycle of length three or four using exactly two attachment edges would contain
two distinct adjacent terminals of a single pole. -/
theorem admissibleFourPole_twoJunctionCycleCondition_proved
    {Letter : Type v} (Q : Letter -> FourPole)
    {n : Nat} [NeZero n] (W : Fin n -> Letter) (hn2 : 2 <= n)
    (hadm : ∀ i, AdmissibleFourPole (Q (W i))) :
    FourPoleTwoJunctionCycleCondition Q W :=
  twoJunctionCycleCondition_of_nonadj Q W hn2
    (fun i => (hadm i).1.1) (fun i => (hadm i).2)

/-- `lem:closure`: a circular word of at least two admissible four-poles is
simple, cubic, has girth at least five, and is cyclically four-connected. -/
theorem fourPole_admissibleClosure_proved
    {Letter : Type v} (Q : Letter -> FourPole)
    {n : Nat} [NeZero n] (W : Fin n -> Letter) (hn2 : 2 <= n)
    (hadmissible : ∀ i, AdmissibleFourPole (Q (W i))) :
    Std.Irrefl (fourPoleCircularGraph Q W).Adj ∧
      IsCubic (fourPoleCircularGraph Q W) ∧
      5 <= (fourPoleCircularGraph Q W).girth ∧
      SimpleGraph.CyclicallyAtLeast (fourPoleCircularGraph Q W) 4 := by
  have hmain := fourPole_distanceControlledClosure Q W hn2
    (fun i => (hadmissible i).1)
    (admissibleFourPole_twoJunctionCycleCondition_proved Q W hn2 hadmissible)
  exact ⟨⟨fun v => (fourPoleCircularGraph Q W).loopless.irrefl v⟩,
    hmain.1, hmain.2.1, hmain.2.2⟩




end SnarkBounds
