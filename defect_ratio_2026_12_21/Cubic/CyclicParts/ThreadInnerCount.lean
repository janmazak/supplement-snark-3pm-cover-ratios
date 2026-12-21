module
public import Cubic.CyclicParts.ThreadMultigraph
public import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
public import Mathlib.Algebra.BigOperators.Ring.Finset

@[expose] public section

/-!
# Counting interior vertices of threads

Leaf module for task S1 (suppression of degree-2 vertices, see `ThreadMultigraph`). Setting as in
`ThreadGraph`: `G` finite simple, `P` finite with every vertex of `P` of degree `2` or `3` in
`G[P]`, branch set `B = branchSet G P`.

Main result `sum_thrInner_eq`: if moreover every vertex of `P` is joined inside `G[P]` to a
vertex of `B`, then `∑ t : Thread G P, thrInner G t = (P \ B).card`.

Proof outline:

* `countP_edges_formula`, `countP_edges_le`, `count_support_le_one`: a vertex outside `B` occurs at
  most once on a thread. A trail uses at most `innerDeg = 2` edges at a non-branch vertex, and each
  interior occurrence uses two of them.
* `card_support_diff_branch`: the non-branch vertices of a thread number `length - 1`, i.e.
  `thrInner`.
* `exists_ray`, `exists_thread_through_vertex`: every `x ∈ P \ B` lies on a thread (a shortest path
  from `x` to `B` inside `P` is a ray; `exists_thread_of_walk` extends it).
* `threadMk_eq_of_support`: threads sharing a non-branch vertex are the same class.
* `sum_thrInner_eq`: double counting over `x ∈ P \ B`.
-/

namespace SimpleGraph

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

omit [Fintype V] [DecidableRel G.Adj] in
/-- Incidences at `x` in a walk of positive length: an interior occurrence of `x` contributes two
edges, an end contributes one. -/
theorem countP_edges_formula (x : V) : ∀ {u v : V} (p : G.Walk u v), 0 < p.length →
    p.edges.countP (fun e => decide (x ∈ e)) + (if x = u then 1 else 0) + (if x = v then 1 else 0)
      = 2 * p.support.count x := by
  intro u v p
  induction p with
  | nil => intro h; simp at h
  | @cons a y w hay q ih =>
    intro _
    have hne : a ≠ y := hay.ne
    have hA : (if x ∈ s(a, y) then 1 else 0) = (if x = a then 1 else 0) + (if x = y then 1 else 0) := by
      by_cases h1 : x = a
      · have h2 : x ≠ y := fun h => hne (h1.symm.trans h)
        simp [h1, hne]
      · by_cases h2 : x = y
        · simp [h2, hne.symm]
        · simp [h1, h2]
    have hB : ∀ (l : List V), (a :: l).count x = l.count x + (if x = a then 1 else 0) := by
      intro l
      rw [List.count_cons]
      by_cases h1 : x = a
      · subst h1; simp
      · simp [h1, Ne.symm h1]
    have hy1 : ∀ (l : List V), (y :: l).count x = l.count x + (if x = y then 1 else 0) := by
      intro l
      rw [List.count_cons]
      by_cases h1 : x = y
      · subst h1; simp
      · simp [h1, Ne.symm h1]
    cases q with
    | nil =>
      simp only [Walk.edges_cons, Walk.edges_nil, Walk.support_cons, Walk.support_nil,
        List.countP_cons, List.countP_nil, decide_eq_true_eq]
      rw [hA, hB, hy1]
      simp
      omega
    | cons hyz q' =>
      have ih' := ih (by simp)
      have hs : (Walk.cons hay (Walk.cons hyz q')).support = a :: (Walk.cons hyz q').support := rfl
      have he : (Walk.cons hay (Walk.cons hyz q')).edges = s(a, y) :: (Walk.cons hyz q').edges := rfl
      rw [hs, he, List.countP_cons, hB]
      simp only [decide_eq_true_eq]
      rw [hA]
      omega

/-- A walk inside `P` meets at most `innerDeg` edges at any vertex (the other ends of the edges
through `x` are distinct neighbours of `x` in `P`). -/
theorem countP_edges_le {P : Finset V} {u v : V} (p : G.Walk u v) (ht : p.IsTrail)
    (hpP : ∀ y ∈ p.support, y ∈ P) (x : V) :
    p.edges.countP (fun e => decide (x ∈ e)) ≤ innerDeg G P x := by
  have hcount : p.edges.countP (fun e => decide (x ∈ e)) =
      (p.edges.filter (fun e => decide (x ∈ e))).length :=
    List.countP_eq_length_filter
  have hnd : (p.edges.filter (fun e => decide (x ∈ e))).Nodup := ht.edges_nodup.filter _
  have hsub : (p.edges.filter (fun e => decide (x ∈ e))).toFinset ⊆
      (innerNbrs G P x).image (fun w => s(x, w)) := by
    intro e he
    rw [List.mem_toFinset, List.mem_filter] at he
    obtain ⟨he1, he2⟩ := he
    obtain ⟨w, rfl⟩ := Sym2.mem_iff_exists.1 (of_decide_eq_true he2)
    rw [Finset.mem_image]
    refine ⟨w, ?_, rfl⟩
    have hadj : G.Adj x w := by
      have := p.edges_subset_edgeSet he1
      rwa [mem_edgeSet] at this
    exact (mem_innerNbrs G).2 ⟨hadj, hpP w (p.snd_mem_support_of_mem_edges he1)⟩
  have h1 := List.toFinset_card_of_nodup hnd
  have h2 := Finset.card_le_card hsub
  have h3 := Finset.card_image_le (s := innerNbrs G P x) (f := fun w => s(x, w))
  rw [hcount, ← h1]
  unfold innerDeg
  omega

/-- A non-branch vertex occurs at most once on a thread. -/
theorem count_support_le_one {P : Finset V}
    (hP : ∀ v ∈ P, 2 ≤ innerDeg G P v ∧ innerDeg G P v ≤ 3)
    {u v : V} {p : G.Walk u v} (hp : IsThread G P p) {x : V} (hxB : x ∉ branchSet G P) :
    p.support.count x ≤ 1 := by
  by_cases hxP : x ∈ P
  · have hdeg := innerDeg_eq_two G hP hxP hxB
    have hu : x ≠ u := by rintro rfl; exact hxB hp.start
    have hv : x ≠ v := by rintro rfl; exact hxB hp.finish
    have hf := countP_edges_formula G x p hp.pos
    have hle := countP_edges_le G p hp.trail hp.inP x
    rw [ite_eq_right hu, ite_eq_right hv] at hf
    omega
  · have hnot : x ∉ p.support := fun h => hxP (hp.inP x h)
    rw [List.count_eq_zero.2 hnot]
    omega

/-- The branch vertices on the support of a walk with interior outside `B`: exactly its two ends. -/
theorem countP_branch_support {P : Finset V} :
    ∀ {u v : V} (p : G.Walk u v), Interior G (branchSet G P) p → 0 < p.length →
      p.support.countP (fun x => decide (x ∈ branchSet G P)) =
        (if u ∈ branchSet G P then 1 else 0) + (if v ∈ branchSet G P then 1 else 0) := by
  intro u v p
  induction p with
  | nil => intro _ h; simp at h
  | @cons a y w hay q ih =>
    intro hI _
    have hI' : (0 < q.length → y ∉ branchSet G P) ∧ Interior G (branchSet G P) q := hI
    cases q with
    | nil =>
      by_cases hyB : y ∈ branchSet G P
      · simp_all [Walk.support_cons, Walk.support_nil, List.countP_cons]
        omega
      · simp_all [Walk.support_cons, Walk.support_nil, List.countP_cons]
    | cons hyz q' =>
      have hyB := hI'.1 (by simp)
      have ih' := ih hI'.2 (by simp)
      rw [Walk.support_cons, List.countP_cons, ih']
      simp [hyB, add_comm]

/-- The non-branch vertices of a thread are distinct and number `length - 1`. -/
theorem card_support_diff_branch {P : Finset V}
    (hP : ∀ v ∈ P, 2 ≤ innerDeg G P v ∧ innerDeg G P v ≤ 3)
    {u v : V} {p : G.Walk u v} (hp : IsThread G P p) :
    (p.support.toFinset \ branchSet G P).card = p.length - 1 := by
  have hnd : (p.support.filter (fun x => decide (x ∉ branchSet G P))).Nodup := by
    rw [List.nodup_iff_count_le_one]
    intro x
    by_cases hxB : x ∈ branchSet G P
    · have hnot : x ∉ p.support.filter (fun x => decide (x ∉ branchSet G P)) := by
        simp [List.mem_filter, hxB]
      rw [List.count_eq_zero.2 hnot]
      omega
    · rw [List.count_filter (by simpa using hxB)]
      exact count_support_le_one G hP hp hxB
  have hset : p.support.toFinset \ branchSet G P =
      (p.support.filter (fun x => decide (x ∉ branchSet G P))).toFinset := by
    ext x
    simp
  have hcnt := countP_branch_support G (P := P) p hp.interior hp.pos
  rw [ite_eq_left hp.start, ite_eq_left hp.finish] at hcnt
  have h1 := p.support.length_eq_countP_add_countP (fun x => decide (x ∈ branchSet G P))
  have h2 : p.support.countP (fun a => decide ¬decide (a ∈ branchSet G P) = true) =
      (p.support.filter (fun x => decide (x ∉ branchSet G P))).length := by
    rw [List.countP_eq_length_filter]
    simp
  have hlen := Walk.length_support p
  have hpos := hp.pos
  rw [hset, List.toFinset_card_of_nodup hnd]
  omega

omit [Fintype V] [DecidableEq V] [DecidableRel G.Adj] in
/-- A path from `a` to `b` whose vertices in `B` are among its ends has interior outside `B`. -/
theorem interior_of_path {B : Finset V} {a b : V} (p : G.Walk a b) (hpath : p.IsPath)
    (hz : ∀ z ∈ p.support, z ∈ B → z = a ∨ z = b) : Interior G B p := by
  induction p with
  | nil => trivial
  | @cons a' y w hay q ih =>
    have hq : q.IsPath := ((Walk.cons_isPath_iff hay q).1 hpath).1
    have ha : a' ∉ q.support := ((Walk.cons_isPath_iff hay q).1 hpath).2
    refine ⟨fun hpos hyB => ?_, ih hq (fun z hzq hzB => ?_)⟩
    · rcases hz y (by simp) hyB with h | h
      · exact hay.ne h.symm
      · subst h
        have hz0 := Walk.length_eq_zero_iff.2 (Walk.isPath_iff_nil.1 hq)
        omega
    · rcases hz z (by simp [hzq]) hzB with h | h
      · exact absurd (h ▸ hzq) ha
      · exact Or.inr h

/-- A shortest path from a vertex `x ∉ B` to `B` inside `P` is a ray: its interior avoids `B`. -/
theorem exists_ray {P : Finset V} {x : V} (hxB : x ∉ branchSet G P)
    (hconn : ∃ b ∈ branchSet G P, ∃ w : G.Walk x b, ∀ y ∈ w.support, y ∈ P) :
    ∃ (b : V) (w : G.Walk x b), b ∈ branchSet G P ∧ w.IsPath ∧ (∀ y ∈ w.support, y ∈ P) ∧
      0 < w.length ∧ Interior G (branchSet G P) w := by
  classical
  have hQ : ∃ n, ∃ b ∈ branchSet G P, ∃ w : G.Walk x b,
      w.IsPath ∧ w.length = n ∧ ∀ y ∈ w.support, y ∈ P := by
    obtain ⟨b, hb, w, hw⟩ := hconn
    exact ⟨_, b, hb, w.bypass, w.bypass_isPath, rfl,
      fun y hy => hw y (w.support_bypass_subset_support hy)⟩
  obtain ⟨b, hb, w, hwP, hwlen, hwsupp⟩ := Nat.find_spec hQ
  have hpos : 0 < w.length := by
    rcases Nat.eq_zero_or_pos w.length with h0 | h0
    · exfalso
      apply hxB
      rw [Walk.eq_of_length_eq_zero h0]
      exact hb
    · exact h0
  refine ⟨b, w, hb, hwP, hwsupp, hpos, ?_⟩
  apply interior_of_path G w hwP
  intro z hz hzB
  by_contra hcon
  obtain ⟨-, hzb⟩ := not_or.1 hcon
  have hsplit := Walk.take_spec w hz
  have hlen := congrArg Walk.length hsplit
  rw [Walk.length_append] at hlen
  have hw2 : 0 < (w.dropUntil z hz).length := by
    rcases Nat.eq_zero_or_pos (w.dropUntil z hz).length with h | h
    · exact absurd (Walk.eq_of_length_eq_zero h) hzb
    · exact h
  have hlt : (w.takeUntil z hz).length < Nat.find hQ := by omega
  exact Nat.find_min hQ hlt
    ⟨z, hzB, w.takeUntil z hz, hwP.takeUntil hz, rfl,
      fun y hy => hwsupp y (w.support_takeUntil_subset_support hz hy)⟩

/-- Every vertex `x ∈ P \ B` with a path to `B` inside `P` lies on a thread. -/
theorem exists_thread_through_vertex {P : Finset V}
    (hP : ∀ v ∈ P, 2 ≤ innerDeg G P v ∧ innerDeg G P v ≤ 3)
    {x : V} (hxB : x ∉ branchSet G P)
    (hconn : ∃ b ∈ branchSet G P, ∃ w : G.Walk x b, ∀ y ∈ w.support, y ∈ P) :
    ∃ (u v : V) (q : G.Walk u v), IsThread G P q ∧ x ∈ q.support := by
  obtain ⟨b, w, hb, hwP, hwsupp, hpos, hI⟩ := exists_ray G hxB hconn
  obtain ⟨u, q, hq, hedges⟩ := exists_thread_of_walk G hP hb (G.edgeFinset.card) w
    (by omega) hwP.isTrail hwsupp hI hpos
  obtain ⟨y, _, hy⟩ := exists_first_edge G w (by rintro rfl; exact hxB hb)
  exact ⟨u, b, q, hq, q.fst_mem_support_of_mem_edges (hedges _ hy)⟩

/-- The non-branch vertices of a thread, as a finite set (well defined on classes). -/
def thrVerts {P : Finset V} (t : Thread G P) : Finset V :=
  Quotient.lift (fun a : ThreadWalk G P => a.2.2.1.support.toFinset \ branchSet G P) (by
    intro a b h
    rcases h with h | h
    · rw [h]
    · rw [h]
      simp [revT, Walk.support_reverse, List.toFinset_reverse]) t

theorem thrVerts_threadMk {P : Finset V} (a : ThreadWalk G P) :
    thrVerts G (threadMk G a) = a.2.2.1.support.toFinset \ branchSet G P :=
  rfl

theorem exists_threadMk {P : Finset V} (t : Thread G P) : ∃ a : ThreadWalk G P, threadMk G a = t :=
  Quotient.exists_rep t

/-- Two thread walks whose supports agree, possibly up to reversal, define the same class. -/
theorem threadMk_eq_of_support {P : Finset V} (a b : ThreadWalk G P)
    (h : a.2.2.1.support = b.2.2.1.support ∨ a.2.2.1.support = b.2.2.1.reverse.support) :
    threadMk G a = threadMk G b := by
  obtain ⟨u₁, v₁, q₁, h₁⟩ := a
  obtain ⟨u₂, v₂, q₂, h₂⟩ := b
  dsimp only at h
  rcases h with h | h
  · exact congrArg (threadMk G) (threadWalk_eq_of_support_eq G h₁ h₂ h)
  · have hab : (⟨u₁, v₁, ⟨q₁, h₁⟩⟩ : ThreadWalk G P) = revT G ⟨u₂, v₂, ⟨q₂, h₂⟩⟩ :=
      threadWalk_eq_of_support_eq G h₁ (IsThread.reverse G h₂) h
    exact (congrArg (threadMk G) hab).trans (Quotient.sound (Or.inr (revT_revT G _).symm))

/-- The counting identity: the interior lengths of the threads add up to the number of non-branch
vertices of `P`, when every vertex of `P` is joined inside `P` to a branch vertex. The `Fintype`
instance is any one (sums do not depend on it). -/
theorem sum_thrInner_eq {P : Finset V}
    (hP : ∀ v ∈ P, 2 ≤ innerDeg G P v ∧ innerDeg G P v ≤ 3)
    (hconn : ∀ x ∈ P, ∃ b ∈ branchSet G P, ∃ w : G.Walk x b, ∀ y ∈ w.support, y ∈ P)
    [Fintype (Thread G P)] :
    ∑ t : Thread G P, thrInner G t = (P \ branchSet G P).card := by
  have hlen : ∀ t : Thread G P, thrInner G t = (thrVerts G t).card := by
    intro t
    obtain ⟨a, rfl⟩ := exists_threadMk G t
    rw [thrInner_threadMk, thrVerts_threadMk]
    exact (card_support_diff_branch G hP a.2.2.2).symm
  have hsub : ∀ t : Thread G P, thrVerts G t ⊆ P \ branchSet G P := by
    intro t
    obtain ⟨a, rfl⟩ := exists_threadMk G t
    intro x hx
    rw [thrVerts_threadMk] at hx
    obtain ⟨h1, h2⟩ := Finset.mem_sdiff.1 hx
    exact Finset.mem_sdiff.2 ⟨a.2.2.2.inP x (List.mem_toFinset.1 h1), h2⟩
  have huniq : ∀ x : V, x ∉ branchSet G P → ∀ t t' : Thread G P,
      x ∈ thrVerts G t → x ∈ thrVerts G t' → t = t' := by
    intro x hxB t t' ht ht'
    obtain ⟨a, rfl⟩ := exists_threadMk G t
    obtain ⟨b, rfl⟩ := exists_threadMk G t'
    rw [thrVerts_threadMk] at ht ht'
    have ha : x ∈ a.2.2.1.support := List.mem_toFinset.1 (Finset.mem_sdiff.1 ht).1
    have hb : x ∈ b.2.2.1.support := List.mem_toFinset.1 (Finset.mem_sdiff.1 ht').1
    exact threadMk_eq_of_support G a b
      (support_eq_or_reverse_of_mem G hP a.2.2.2 b.2.2.2 ha hb hxB)
  have hex : ∀ x ∈ P \ branchSet G P, ∃ t : Thread G P, x ∈ thrVerts G t := by
    intro x hx
    obtain ⟨hxP, hxB⟩ := Finset.mem_sdiff.1 hx
    obtain ⟨u, v, q, hq, hxq⟩ := exists_thread_through_vertex G hP hxB (hconn x hxP)
    refine ⟨threadMk G ⟨u, v, ⟨q, hq⟩⟩, ?_⟩
    rw [thrVerts_threadMk]
    exact Finset.mem_sdiff.2 ⟨List.mem_toFinset.2 hxq, hxB⟩
  have hfib : ∀ x ∈ P \ branchSet G P,
      ∑ t : Thread G P, (if x ∈ thrVerts G t then 1 else 0) = 1 := by
    intro x hx
    obtain ⟨t0, ht0⟩ := hex x hx
    have hxB := (Finset.mem_sdiff.1 hx).2
    rw [Finset.sum_boole, Nat.cast_id, Finset.card_eq_one]
    refine ⟨t0, ?_⟩
    ext t
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    constructor
    · intro ht
      exact huniq x hxB t t0 ht ht0
    · rintro rfl
      exact ht0
  calc ∑ t : Thread G P, thrInner G t
      = ∑ t : Thread G P, (thrVerts G t).card :=
        Finset.sum_congr rfl (fun t _ => hlen t)
    _ = ∑ t : Thread G P, ∑ x ∈ P \ branchSet G P, (if x ∈ thrVerts G t then 1 else 0) := by
        refine Finset.sum_congr rfl (fun t _ => ?_)
        rw [Finset.sum_boole, Nat.cast_id]
        congr 1
        ext x
        simp only [Finset.mem_filter]
        exact ⟨fun h => ⟨hsub t h, h⟩, fun h => h.2⟩
    _ = ∑ x ∈ P \ branchSet G P, ∑ t : Thread G P, (if x ∈ thrVerts G t then 1 else 0) :=
        Finset.sum_comm
    _ = ∑ x ∈ P \ branchSet G P, 1 := Finset.sum_congr rfl (fun x hx => hfib x hx)
    _ = (P \ branchSet G P).card := by simp

end SimpleGraph
