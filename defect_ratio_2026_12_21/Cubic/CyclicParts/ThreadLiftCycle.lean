module
public import Cubic.CyclicParts.ThreadCubic
public import Cubic.CyclicParts.ThreadEdges
public import Cubic.CyclicParts.ThreadLift
public import Cubic.CyclicParts.ThreadVerts

@[expose] public section

/-!
# Branch vertices of lifted thread walks

Leaf module for tasks A3.1 to A3.3, companion to `ThreadLift`. It repeats `exists_lift_walk`
with one extra conjunct: every branch vertex of the lift is a vertex of the multigraph walk.
A branch vertex of the lift lies on a thread walk, hence is one of its ends by
`mem_ends_of_interior`, and ends of threads are vertices of the multigraph walk. It also
proves `lift_isTrail`: a closed lift whose edges decompose, in order, over the threads of a
`threadGraph` cycle is a trail. It also proves `lift_isCycle`: the closed lift of a
`threadGraph` cycle is a cycle of `G`.
-/

namespace SimpleGraph

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- A walk of `threadGraph G P` lifts to a walk of `G` as in `exists_lift_walk`, and every
branch vertex of the lift is a vertex of the multigraph walk. -/
theorem exists_lift_walk_branch {P : Finset V} :
    ∀ {x z : V} (p : Graph.Walk (G := threadGraph G P) x z), x ∈ branchSet G P →
      ∃ q : G.Walk x z,
        q.length = (p.edges.map fun t => thrInner G t + 1).sum ∧
        (∀ w ∈ q.support, w ∈ P) ∧
        (∀ w ∈ q.support, w ∈ branchSet G P ∨ ∃ t ∈ p.edges, w ∈ thrVerts G t) ∧
        (∀ w ∈ p.vertices, w ∈ q.support) ∧
        (∀ w ∈ q.support, w ∈ branchSet G P → w ∈ p.vertices) := by
  intro x z p
  induction p with
  | nil w =>
    intro hx
    refine ⟨SimpleGraph.Walk.nil, by simp, ?_, ?_, ?_, ?_⟩
    · intro w hw
      rw [SimpleGraph.Walk.support_nil, List.mem_singleton] at hw
      subst hw
      exact (Finset.mem_filter.1 hx).1
    · intro w hw
      rw [SimpleGraph.Walk.support_nil, List.mem_singleton] at hw
      subst hw
      exact Or.inl hx
    · intro w hw
      simp only [Graph.Walk.vertices, List.mem_singleton] at hw
      subst hw
      exact SimpleGraph.Walk.start_mem_support _
    · intro w hw hwB
      rw [SimpleGraph.Walk.support_nil, List.mem_singleton] at hw
      subst hw
      simp only [Graph.Walk.vertices, List.mem_singleton]
  | @cons x y z t h p ih =>
    intro hx
    have hy : y ∈ branchSet G P := Finset.mem_coe.1 h.right_mem
    obtain ⟨r, hr, hrt⟩ := exists_walk_of_isLink G h
    obtain ⟨q, hql, hqP, hqv, hqs, hqb⟩ := ih hy
    have hlen : r.length = thrInner G t + 1 := by
      have h1 : thrInner G t = r.length - 1 := by
        rw [← hrt]
        exact thrInner_threadMk G _
      have := hr.pos
      omega
    refine ⟨r.append q, ?_, ?_, ?_, ?_, ?_⟩
    · rw [SimpleGraph.Walk.length_append, hql, hlen, Graph.Walk.edges_cons]
      simp only [List.map_cons, List.sum_cons]
    · intro w hw
      rcases (SimpleGraph.Walk.mem_support_append_iff _ _).1 hw with hw | hw
      · exact hr.inP w hw
      · exact hqP w hw
    · intro w hw
      rcases (SimpleGraph.Walk.mem_support_append_iff _ _).1 hw with hw | hw
      · by_cases hwB : w ∈ branchSet G P
        · exact Or.inl hwB
        · refine Or.inr ⟨t, by simp [Graph.Walk.edges_cons], ?_⟩
          rw [← hrt, thrVerts_threadMk]
          exact Finset.mem_sdiff.2 ⟨List.mem_toFinset.2 hw, hwB⟩
      · rcases hqv w hw with hwB | ⟨t', ht', hw'⟩
        · exact Or.inl hwB
        · exact Or.inr ⟨t', by simp [Graph.Walk.edges_cons, ht'], hw'⟩
    · intro w hw
      simp only [Graph.Walk.vertices, List.mem_cons] at hw
      rcases hw with rfl | hw
      · exact (SimpleGraph.Walk.mem_support_append_iff _ _).2 (Or.inl (SimpleGraph.Walk.start_mem_support _))
      · exact (SimpleGraph.Walk.mem_support_append_iff _ _).2 (Or.inr (hqs w hw))
    · intro w hw hwB
      simp only [Graph.Walk.vertices, List.mem_cons]
      rcases (SimpleGraph.Walk.mem_support_append_iff _ _).1 hw with hw | hw
      · rcases mem_ends_of_interior G (branchSet G P) r hr.interior w hw hwB with rfl | rfl
        · exact Or.inl rfl
        · exact Or.inr (Graph.Walk.start_mem_vertices p)
      · exact Or.inr (hqb w hw hwB)

/-- A closed lift whose edges are the concatenation, in order, of thread walks representing
the edges of a `threadGraph` cycle is a trail. Each piece is nodup because threads are
trails; pieces for distinct cycle edges share no edge by `thread_edge_disjoint`, using that
the cycle walk itself is a trail. The length and support hypotheses are kept from the target
statement; the edge decomposition below implies them and is what the proof uses. -/
theorem lift_isTrail {P : Finset V} (hP : ∀ v ∈ P, 2 ≤ innerDeg G P v ∧ innerDeg G P v ≤ 3)
    (C : Graph.Walk.Cycle (G := threadGraph G P)) {q : G.Walk C.base C.base}
    (hq : q.length = (C.walk.edges.map fun t => thrInner G t + 1).sum)
    (hsupp : ∀ w ∈ q.support, w ∈ branchSet G P ∨ ∃ t ∈ C.walk.edges, w ∈ thrVerts G t)
    (hedge : ∃ reps : List (ThreadWalk G P),
      List.Forall₂ (fun a t => threadMk G a = t) reps C.walk.edges ∧
      q.edges = (reps.map fun a => a.2.2.1.edges).flatten) :
    q.IsTrail := by
  have _hq := hq
  have _hsupp := hsupp
  obtain ⟨reps, hmem, hedge_edges⟩ := hedge
  have htrail : C.walk.edges.Nodup := C.toCircuit.trail
  -- Concatenating nodup lists with pairwise no common element stays nodup.
  have happ : ∀ (l₁ l₂ : List (Sym2 V)), l₁.Nodup → l₂.Nodup →
      (∀ e ∈ l₁, e ∉ l₂) → (l₁ ++ l₂).Nodup := by
    intro l₁ l₂
    induction l₁ with
    | nil => intro _ h₂ _; simpa using h₂
    | cons x xs ih =>
      intro hx htail hdisj
      have hx1 : x ∉ xs := (List.nodup_cons.1 hx).1
      have hx2 : xs.Nodup := (List.nodup_cons.1 hx).2
      have hdisj' : ∀ e ∈ xs, e ∉ l₂ :=
        fun e he => hdisj e (List.mem_cons.2 (Or.inr he))
      have hxs : (xs ++ l₂).Nodup := ih hx2 htail hdisj'
      have hnl : x ∉ l₂ := hdisj x (List.mem_cons.2 (Or.inl rfl))
      rw [List.cons_append, List.nodup_cons, List.mem_append]
      exact ⟨fun h => h.elim hx1 hnl, hxs⟩
  -- Every representative used in the decomposition has its class on the cycle walk.
  have lookup : ∀ (rest : List (ThreadWalk G P)) (ts' : List (Thread G P)),
      List.Forall₂ (fun a t => threadMk G a = t) rest ts' →
      ∀ (b : ThreadWalk G P), b ∈ rest → ∃ t' ∈ ts', threadMk G b = t' := by
    intro rest ts' h
    induction h with
    | nil => intro b hb; simp at hb
    | @cons c t cs ts'' hc hrest ih =>
      intro b hb
      rw [List.mem_cons] at hb
      rcases hb with rfl | hb
      · exact ⟨t, List.mem_cons.2 (Or.inl rfl), hc⟩
      · obtain ⟨t', ht', heq⟩ := ih b hb
        exact ⟨t', List.mem_cons.2 (Or.inr ht'), heq⟩
  -- The concatenated edge lists are nodup.
  have main : ∀ (reps : List (ThreadWalk G P)) (ts : List (Thread G P)),
      List.Forall₂ (fun a t => threadMk G a = t) reps ts → ts.Nodup →
      ((reps.map fun a => a.2.2.1.edges).flatten).Nodup := by
    intro reps ts h
    induction h with
    | nil => intro _; simp
    | @cons a t rest ts' ha hrest ih =>
      intro hnodup
      have hnot : t ∉ ts' := (List.nodup_cons.1 hnodup).1
      have htail : ts'.Nodup := (List.nodup_cons.1 hnodup).2
      simp only [List.map_cons, List.flatten_cons]
      refine happ _ _ a.2.2.2.trail.edges_nodup (ih htail) ?_
      intro e he hflat
      rw [List.mem_flatten] at hflat
      obtain ⟨s, hs, hes⟩ := hflat
      obtain ⟨b, hb, rfl⟩ := List.mem_map.1 hs
      have hes' : e ∈ b.2.2.1.edges := hes
      obtain ⟨t', ht', hbt⟩ := lookup rest ts' hrest b hb
      have hne : threadMk G a ≠ threadMk G b := by
        intro heq
        rw [ha, hbt] at heq
        rw [heq] at hnot
        exact hnot ht'
      exact thread_edge_disjoint G hP hne he hes'
  refine SimpleGraph.Walk.IsTrail.mk ?_
  rw [hedge_edges]
  exact main reps C.walk.edges hmem htrail

/-- The closed lift of a `threadGraph` cycle is a cycle of `G`.

Take `q` from `exists_lift_walk_branch` applied to `C.walk`, strengthened so that the
lift also records its thread representatives (for `lift_isTrail`) and the cardinalities
of its branch and non-branch vertex sets. The trail condition comes from `lift_isTrail`;
nonemptiness and the tail nodup come from comparing the vertex-set cardinality with the
walk length. -/
theorem lift_isCycle {P : Finset V} (hP : ∀ v ∈ P, 2 ≤ innerDeg G P v ∧ innerDeg G P v ≤ 3)
    (C : Graph.Walk.Cycle (G := threadGraph G P)) :
    ∃ q : G.Walk C.base C.base, q.IsCycle ∧ (∀ w ∈ q.support, w ∈ P) ∧
      (∀ w ∈ q.support, w ∈ branchSet G P ∨ ∃ t ∈ C.walk.edges, w ∈ thrVerts G t) ∧
      q.length = (C.walk.edges.map fun t => thrInner G t + 1).sum ∧
      (∀ w ∈ q.support, w ∈ branchSet G P → w ∈ C.vertexSupport) := by
  have hbase : C.base ∈ branchSet G P := by
    have hbmem := Graph.Walk.Cycle.base_mem_vertexSupport C
    have hsub := Graph.Walk.Cycle.vertexSupport_subset_vertexSet C
    exact Finset.mem_coe.1 (hsub hbmem)
  have hTop0 : C.base ∉ C.walk.tails.tail := by
    generalize hCw : C.walk = w
    have hS : w.tails.Nodup := by
      rw [← hCw]
      exact C.simple
    cases w with
    | nil =>
      show C.base ∉ ([] : List V)
      simp
    | cons =>
      exact (List.nodup_cons.1 hS).1
  suffices gen : ∀ {x z : V} (p : Graph.Walk (G := threadGraph G P) x z),
      x ∈ branchSet G P → p.edges.Nodup → p.tails.Nodup → C.base ∉ p.tails.tail →
      z = C.base →
      ∃ (q : G.Walk x z) (reps : List (ThreadWalk G P)),
        q.length = (p.edges.map fun t => thrInner G t + 1).sum ∧
        (∀ w ∈ q.support, w ∈ P) ∧
        (∀ w ∈ q.support, w ∈ branchSet G P ∨ ∃ t ∈ p.edges, w ∈ thrVerts G t) ∧
        (∀ w ∈ p.vertices, w ∈ q.support) ∧
        (∀ w ∈ q.support, w ∈ branchSet G P → w ∈ p.vertices) ∧
        List.Forall₂ (fun a t => threadMk G a = t) reps p.edges ∧
        q.edges = (reps.map fun a => a.2.2.1.edges).flatten ∧
        q.length = (q.support.toFinset \ branchSet G P).card + p.edges.length ∧
        q.support.toFinset ∩ branchSet G P = p.tails.toFinset ∪ ({z} : Finset V) by
    obtain ⟨q, reps, hlen, hinP, hsupp, _hverts, hbranch, hedgeF, hedgeE, hnonB, hBpart⟩ :=
      gen C.walk hbase C.trail C.simple hTop0 rfl
    have htrail : q.IsTrail :=
      lift_isTrail G hP C hlen hsupp ⟨reps, hedgeF, hedgeE⟩
    have hE : 0 < C.walk.edges.length := by
      have h1 : 0 < C.walk.length := C.nonempty
      rw [Graph.Walk.length_eq_edges_length] at h1
      exact h1
    have hEpos : 0 < (C.walk.edges.map fun t => thrInner G t + 1).sum := by
      cases hE' : C.walk.edges with
      | nil =>
        rw [hE'] at hE
        simp at hE
      | cons t ts =>
        simp only [List.map_cons, List.sum_cons]
        have hnn : 0 ≤ (ts.map fun t => thrInner G t + 1).sum := Nat.zero_le _
        omega
    have hpos : 0 < q.length := by
      rw [hlen]
      exact hEpos
    have hne : q ≠ SimpleGraph.Walk.nil := fun h => by
      subst h
      simp at hpos
    have hqN : ¬ q.Nil := fun hn => hne (hn.eq_nil)
    have tailsLen : ∀ {a b : V} (p : Graph.Walk (G := threadGraph G P) a b),
        p.tails.length = p.edges.length := by
      intro a b p
      induction p with
      | nil _ => rfl
      | @cons _ _ _ _ _ p ih =>
        simp only [Graph.Walk.tails, Graph.Walk.edges, List.length_cons, ih]
    have htailsLen : C.walk.tails.length = C.walk.edges.length := tailsLen C.walk
    have hBfin : q.support.toFinset ∩ branchSet G P = C.walk.tails.toFinset := by
      rw [hBpart]
      ext w
      simp only [Finset.mem_union, Finset.mem_singleton, List.mem_toFinset]
      constructor
      · rintro (h | rfl)
        · exact h
        · exact Graph.Walk.Cycle.base_mem_tails C
      · intro h
        exact Or.inl h
    have hcardB : (q.support.toFinset ∩ branchSet G P).card = C.walk.tails.length := by
      rw [hBfin]
      exact List.toFinset_card_of_nodup C.simple
    have hsplit := Finset.card_sdiff_add_card_inter (q.support.toFinset) (branchSet G P)
    have hsup_eq : q.support = C.base :: q.support.tail :=
      (SimpleGraph.Walk.cons_tail_support q).symm
    have htail : q.support.tail.toFinset = q.support.toFinset := by
      ext w
      simp only [List.mem_toFinset]
      constructor
      · intro hm
        exact List.mem_of_mem_tail hm
      · intro hm
        by_cases hwB : w ∈ branchSet G P
        · by_cases heq : w = C.base
          · subst heq
            exact SimpleGraph.Walk.end_mem_tail_support hqN
          · rw [hsup_eq, List.mem_cons] at hm
            rcases hm with rfl | hm
            · exact absurd rfl heq
            · exact hm
        · have hne : w ≠ C.base := by
            rintro rfl
            exact hwB hbase
          rw [hsup_eq, List.mem_cons] at hm
          rcases hm with rfl | hm
          · exact absurd rfl hne
          · exact hm
    have htailLen : q.support.tail.length = q.length := by
      have h1 := SimpleGraph.Walk.length_support q
      have h2 : q.support.length = q.support.tail.length + 1 := by
        conv_lhs => rw [hsup_eq]
        rfl
      omega
    have hcardTail : q.support.tail.toFinset.card = q.support.tail.length := by
      rw [htail, ← hsplit, hcardB, htailsLen, ← hnonB, htailLen]
    have hnodup : q.support.tail.Nodup := by
      have h1 : (q.support.tail : Multiset V).toFinset.card = (q.support.tail : Multiset V).card := by
        rw [Multiset.coe_card]
        exact hcardTail
      exact Multiset.coe_nodup.1 (Multiset.toFinset_card_eq_card_iff_nodup.1 h1)
    have hisC : q.IsCycle := (SimpleGraph.Walk.isCycle_def q).2 ⟨htrail, hne, hnodup⟩
    exact ⟨q, hisC, hinP, hsupp, hlen, fun w hm hwB => hbranch w hm hwB⟩
  intro x z p
  induction p with
  | nil w =>
    intro hx _ _ _ _
    refine ⟨SimpleGraph.Walk.nil, [], by simp, ?_, ?_, ?_, ?_, List.Forall₂.nil, by simp,
      ?_, ?_⟩
    · intro w hw
      rw [SimpleGraph.Walk.support_nil, List.mem_singleton] at hw
      subst hw
      exact (Finset.mem_filter.1 hx).1
    · intro w hw
      rw [SimpleGraph.Walk.support_nil, List.mem_singleton] at hw
      subst hw
      exact Or.inl hx
    · intro w hw
      simp only [Graph.Walk.vertices, List.mem_singleton] at hw
      subst hw
      exact SimpleGraph.Walk.start_mem_support _
    · intro w hw hwB
      rw [SimpleGraph.Walk.support_nil, List.mem_singleton] at hw
      subst hw
      simp only [Graph.Walk.vertices, List.mem_singleton]
    · have hwB : w ∈ branchSet G P := hx
      have hsup0 : (SimpleGraph.Walk.nil : G.Walk w w).support = [w] :=
        SimpleGraph.Walk.support_nil
      have hlen0 : (SimpleGraph.Walk.nil : G.Walk w w).length = 0 :=
        SimpleGraph.Walk.length_nil
      have heen0 : (Graph.Walk.nil (G := threadGraph G P) w).edges = [] :=
        Graph.Walk.edges_nil w
      have hsd : ({w} : Finset V) \ branchSet G P = ∅ :=
        Finset.sdiff_eq_empty_iff_subset.2 (Finset.singleton_subset_iff.2 hwB)
      simp [hsup0, hsd, hlen0, heen0]
    · have hwB : w ∈ branchSet G P := hx
      have hsup0 : (SimpleGraph.Walk.nil : G.Walk w w).support = [w] :=
        SimpleGraph.Walk.support_nil
      have ht0 : (Graph.Walk.nil (G := threadGraph G P) w).tails = [] := rfl
      have hsub : ({w} : Finset V) ∩ branchSet G P = {w} :=
        Finset.inter_eq_left.2 (Finset.singleton_subset_iff.2 hwB)
      simp [hsup0, ht0, hsub]
  | @cons x y z t h p ih =>
    intro hx htra htails h0 hz
    have hy : y ∈ branchSet G P := Finset.mem_coe.1 h.right_mem
    obtain ⟨r, hr, hrt⟩ := exists_walk_of_isLink G h
    have htra' : (t :: p.edges).Nodup := htra
    have htails' : (x :: p.tails).Nodup := htails
    have het : t ∉ p.edges := (List.nodup_cons.1 htra').1
    have h0A : C.base ∉ p.tails := h0
    have h0' : C.base ∉ p.tails.tail := fun hm => h0A (List.mem_of_mem_tail hm)
    obtain ⟨Q, reps', hql, hqP, hqv, hqs, hqb, hedgeF', hedgeE', hnonB', hBpart'⟩ :=
      ih hy (List.nodup_cons.1 htra').2 (List.nodup_cons.1 htails').2 h0' hz
    have hlen : r.length = thrInner G t + 1 := by
      have h1 : thrInner G t = r.length - 1 := by
        rw [← hrt]
        exact thrInner_threadMk G _
      have := hr.pos
      omega
    refine ⟨r.append Q, ⟨x, y, r, hr⟩ :: reps', ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [SimpleGraph.Walk.length_append, hql, hlen, Graph.Walk.edges_cons]
      simp only [List.map_cons, List.sum_cons]
    · intro w hw
      rcases (SimpleGraph.Walk.mem_support_append_iff _ _).1 hw with hw | hw
      · exact hr.inP w hw
      · exact hqP w hw
    · intro w hw
      rcases (SimpleGraph.Walk.mem_support_append_iff _ _).1 hw with hw | hw
      · by_cases hwB : w ∈ branchSet G P
        · exact Or.inl hwB
        · refine Or.inr ⟨t, by simp [Graph.Walk.edges_cons], ?_⟩
          rw [← hrt, thrVerts_threadMk]
          exact Finset.mem_sdiff.2 ⟨List.mem_toFinset.2 hw, hwB⟩
      · rcases hqv w hw with hwB | ⟨t', ht', hw'⟩
        · exact Or.inl hwB
        · exact Or.inr ⟨t', by simp [Graph.Walk.edges_cons, ht'], hw'⟩
    · intro w hw
      simp only [Graph.Walk.vertices, List.mem_cons] at hw
      rcases hw with rfl | hw
      · exact (SimpleGraph.Walk.mem_support_append_iff _ _).2
          (Or.inl (SimpleGraph.Walk.start_mem_support _))
      · exact (SimpleGraph.Walk.mem_support_append_iff _ _).2 (Or.inr (hqs w hw))
    · intro w hw hwB
      simp only [Graph.Walk.vertices, List.mem_cons]
      rcases (SimpleGraph.Walk.mem_support_append_iff _ _).1 hw with hw | hw
      · rcases mem_ends_of_interior G (branchSet G P) r hr.interior w hw hwB with rfl | rfl
        · exact Or.inl rfl
        · exact Or.inr (Graph.Walk.start_mem_vertices p)
      · exact Or.inr (hqb w hw hwB)
    · exact List.Forall₂.cons hrt hedgeF'
    · have e1 : (r.append Q).edges = r.edges ++ Q.edges :=
        SimpleGraph.Walk.edges_append r Q
      have e2 : ((⟨x, y, r, hr⟩ :: reps').map fun a => a.2.2.1.edges).flatten =
          r.edges ++ (reps'.map fun a => a.2.2.1.edges).flatten := rfl
      rw [e1, hedgeE', e2]
    · have hdiff : (r.support.toFinset \ branchSet G P).card = r.length - 1 :=
        card_support_diff_branch G hP hr
      have hsupQ : Q.support = y :: Q.support.tail :=
        (SimpleGraph.Walk.cons_tail_support Q).symm
      have hunion : (r.append Q).support.toFinset \ branchSet G P =
          (r.support.toFinset \ branchSet G P) ∪ (Q.support.toFinset \ branchSet G P) := by
        rw [SimpleGraph.Walk.support_append, List.toFinset_append]
        ext w
        simp only [Finset.mem_sdiff, Finset.mem_union, List.mem_toFinset]
        constructor
        · rintro ⟨hm | hm, hb⟩
          · exact Or.inl ⟨hm, hb⟩
          · exact Or.inr ⟨List.mem_of_mem_tail hm, hb⟩
        · rintro (⟨hm, hb⟩ | ⟨hm, hb⟩)
          · exact ⟨Or.inl hm, hb⟩
          · have hne : w ≠ y := by
              rintro rfl
              exact hb hy
            rw [hsupQ, List.mem_cons] at hm
            rcases hm with rfl | hm
            · exact absurd rfl hne
            · exact ⟨Or.inr hm, hb⟩
      have hdisj : Disjoint (r.support.toFinset \ branchSet G P)
          (Q.support.toFinset \ branchSet G P) := by
        rw [Finset.disjoint_left]
        intro w h1 h2
        obtain ⟨h1m, h1B⟩ := Finset.mem_sdiff.1 h1
        obtain ⟨h2m, h2B⟩ := Finset.mem_sdiff.1 h2
        have ht0 : w ∈ thrVerts G t := by
          rw [← hrt, thrVerts_threadMk]
          exact Finset.mem_sdiff.2 ⟨h1m, h1B⟩
        rcases hqv w (List.mem_toFinset.1 h2m) with hB | ⟨t', htS, htw⟩
        · exact absurd hB h2B
        · have heq : t = t' := thrVerts_eq G hP ht0 htw
          rw [← heq] at htS
          exact absurd htS het
      rw [SimpleGraph.Walk.length_append, hunion, Finset.card_union_of_disjoint hdisj, hdiff,
        hnonB']
      have hr1 : 0 < r.length := hr.pos
      simp only [Graph.Walk.edges_cons, List.length_cons]
      omega
    · have hzB : z ∈ branchSet G P := by
        rw [hz]
        exact hbase
      have htailsB : ∀ w ∈ p.tails, w ∈ (threadGraph G P).vertexSet :=
        fun w hw => Graph.Walk.tails_subset_vertexSet p w hw
      have htailsC : (Graph.Walk.cons t h p).tails = x :: p.tails := rfl
      ext w
      simp only [Finset.mem_inter, List.mem_toFinset,
        SimpleGraph.Walk.mem_support_append_iff, Finset.mem_union, List.mem_toFinset,
        htailsC, List.mem_cons, Finset.mem_singleton]
      constructor
      · rintro ⟨hm | hm, hwB⟩
        · have he := mem_ends_of_interior G (branchSet G P) r hr.interior w hm hwB
          rcases he with hwx | hwy
          · exact Or.inl (Or.inl hwx)
          · have hyv := Graph.Walk.start_mem_vertices p
            have htor := (Graph.Walk.mem_vertices_iff_mem_tails_or_eq_end p y).1 hyv
            rw [hwy]
            rcases htor with htor | htor
            · exact Or.inl (Or.inr htor)
            · exact Or.inr htor
        · have hmem : w ∈ Q.support.toFinset ∩ branchSet G P :=
            Finset.mem_inter.2 ⟨List.mem_toFinset.2 hm, hwB⟩
          rw [hBpart'] at hmem
          simp only [Finset.mem_union, List.mem_toFinset, Finset.mem_singleton] at hmem
          rcases hmem with hmem | hmem
          · exact Or.inl (Or.inr hmem)
          · exact Or.inr hmem
      · rintro (hm | hm)
        · rcases hm with rfl | hm
          · exact ⟨Or.inl (SimpleGraph.Walk.start_mem_support r), hx⟩
          · have hmemV : w ∈ p.vertices :=
              (Graph.Walk.mem_vertices_iff_mem_tails_or_eq_end p w).2 (Or.inl hm)
            have hQs : w ∈ Q.support := hqs w hmemV
            exact ⟨Or.inr hQs, Finset.mem_coe.1 (htailsB w hm)⟩
        · have hzQ : w ∈ Q.support := by
            rw [hm]
            exact hqs z (Graph.Walk.finish_mem_vertices p)
          exact ⟨Or.inr hzQ, by rw [hm]; exact hzB⟩

end SimpleGraph
