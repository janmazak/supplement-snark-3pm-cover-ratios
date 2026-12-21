module
public import Cubic.CyclicParts.ThreadCount
public import Mathlib.Combinatorics.SimpleGraph.Walk.Operations
public import Mathlib.Combinatorics.SimpleGraph.Trails
public import Mathlib.Data.List.Nodup

@[expose] public section

/-!
# Uniqueness of threads through a non-branch vertex

Leaf module for task S1 (see `ThreadGraph`, `ThreadCount`). Setting: `G` finite simple, `P` finite
with every vertex of `P` of degree `2` or `3` in `G[P]`, branch set `B = branchSet G P`.

* `interior_reverse`, `IsThread.reverse`: reversing a thread gives a thread.
* `support_eq_or_reverse_of_mem`: if `x ∉ B` lies on threads `q₁` and `q₂`, then `q₁` and `q₂`
  have the same support or the support of `q₂` reversed. Proof: a thread is split at `x` into two
  rays `x → end`; each ray starts with one of the two `P`-neighbours of `x`, and `x` has exactly two
  of them. Rays with the same first step have the same support (`support_eq_of_thread_suffix`).
* `not_mem_of_not_eq_or_reverse`: threads not equal up to reversal share no non-branch vertex.
-/

namespace SimpleGraph

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

omit [Fintype V] [DecidableEq V] [DecidableRel G.Adj] in
/-- Interior condition on `p.concat h`: the old end of `p` becomes an interior vertex. -/
theorem interior_concat (B : Finset V) {a b c : V} (p : G.Walk a b) (h : G.Adj b c) :
    Interior G B (p.concat h) ↔ Interior G B p ∧ (0 < p.length → b ∉ B) := by
  induction p with
  | nil => rw [Walk.concat_nil]; simp [Interior]
  | @cons u y w h' q ih =>
    cases q with
    | nil => rw [Walk.concat_cons, Walk.concat_nil]; simp [Interior]
    | cons h2 q2 =>
      rw [Walk.concat_cons, interior_cons_iff, ih]
      simp only [Walk.length_concat, Walk.length_cons, Interior]
      have h1 : ∀ n : ℕ, 0 < n + 1 := fun n => Nat.succ_pos n
      simp only [h1, forall_const, and_assoc]

omit [Fintype V] [DecidableEq V] [DecidableRel G.Adj] in
/-- Interiority is invariant under reversal. -/
theorem interior_reverse (B : Finset V) {a b : V} (p : G.Walk a b) :
    Interior G B p.reverse ↔ Interior G B p := by
  induction p with
  | nil => simp [Interior]
  | @cons u y w h q ih =>
    rw [Walk.reverse_cons, ← Walk.concat_eq_append, interior_concat, ih, Walk.length_reverse,
      interior_cons_iff, and_comm]

/-- A thread reversed is a thread. -/
theorem IsThread.reverse {P : Finset V} {u v : V} {p : G.Walk u v} (h : IsThread G P p) :
    IsThread G P p.reverse where
  pos := by rw [Walk.length_reverse]; exact h.pos
  trail := h.trail.reverse _
  inP := by
    intro x hx
    rw [Walk.support_reverse, List.mem_reverse] at hx
    exact h.inP x hx
  start := h.finish
  finish := h.start
  interior := (interior_reverse G _ _).2 h.interior

/-- The inside condition on a walk: a trail in `P` with interior outside `B` (no condition on the
ends). -/
abbrev IsTrailIn (P : Finset V) (B : Finset V) {a b : V} (p : G.Walk a b) : Prop :=
  p.IsTrail ∧ (∀ x ∈ p.support, x ∈ P) ∧ Interior G B p

omit [Fintype V] [DecidableEq V] [DecidableRel G.Adj] in
theorem isTrailIn_reverse {P B : Finset V} {a b : V} {p : G.Walk a b} (h : IsTrailIn G P B p) :
    IsTrailIn G P B p.reverse := by
  obtain ⟨ht, hP, hI⟩ := h
  refine ⟨ht.reverse _, ?_, (interior_reverse G B _).2 hI⟩
  intro x hx
  rw [Walk.support_reverse, List.mem_reverse] at hx
  exact hP x hx

omit [Fintype V] [DecidableEq V] [DecidableRel G.Adj] in
theorem isTrailIn_reverse_iff {P B : Finset V} {a b : V} (p : G.Walk a b) :
    IsTrailIn G P B p.reverse ↔ IsTrailIn G P B p := by
  constructor
  · intro h
    simpa using isTrailIn_reverse G h
  · exact isTrailIn_reverse G

/-- Splitting a walk at an interior vertex `x`: the walk is the reverse of a ray from `x` to its
start followed by a ray from `x` to its end. Both rays are inside `P` with interior outside `B`. -/
theorem exists_split {P : Finset V} :
    ∀ {w v : V} (r : G.Walk w v), r.IsTrail → (∀ z ∈ r.support, z ∈ P) →
      Interior G (branchSet G P) r → ∀ x ∈ r.support, x ∉ branchSet G P →
      ∃ (R : G.Walk x w) (R' : G.Walk x v), r = R.reverse.append R' ∧
        IsTrailIn G P (branchSet G P) R.reverse ∧ IsTrailIn G P (branchSet G P) R' := by
  intro w v r
  induction r with
  | nil =>
    intro _ hPs _ x hx _
    rw [Walk.support_nil, List.mem_singleton] at hx
    subst hx
    have hxP : x ∈ P := hPs x (by simp)
    refine ⟨Walk.nil, Walk.nil, by simp, ⟨by simp, fun z hz => ?_, by simp [Interior]⟩,
      ⟨by simp, fun z hz => ?_, by simp [Interior]⟩⟩ <;>
      · simp at hz; subst hz; exact hxP
  | @cons u y z h q ih =>
    intro hT hPs hI x hx hxB
    by_cases hxu : x = u
    · subst hxu
      refine ⟨Walk.nil, Walk.cons h q, by simp, ⟨by simp, fun z hz => ?_, by simp [Interior]⟩,
        ⟨hT, hPs, hI⟩⟩
      simp at hz; subst hz; exact hPs _ (by simp)
    · have hx' : x ∈ q.support := by
        rw [Walk.support_cons, List.mem_cons] at hx
        rcases hx with h0 | h0
        · exact absurd h0 hxu
        · exact h0
      have hqT : q.IsTrail := hT.of_cons
      have hqP : ∀ z ∈ q.support, z ∈ P := fun z hz =>
        hPs z (by rw [Walk.support_cons]; exact List.mem_cons_of_mem _ hz)
      have hqI : Interior G (branchSet G P) q := ((interior_cons_iff G _ _ _).1 hI).2
      obtain ⟨R₁, R₁', hEq, hR₁, hR₁'⟩ := ih hqT hqP hqI x hx' hxB
      have hyB : 0 < R₁.reverse.length → y ∉ branchSet G P := by
        intro hpos
        apply ((interior_cons_iff G _ _ _).1 hI).1
        rw [hEq, Walk.length_append]
        omega
      have hsnot : s(u, y) ∉ q.edges := ((Walk.isTrail_cons _ _).1 hT).2
      have hwP : u ∈ P := hPs u (by simp)
      refine ⟨R₁.append (Walk.cons h.symm Walk.nil), R₁', ?_, ?_, hR₁'⟩
      · rw [hEq]
        simp
      · have hrev : (R₁.append (Walk.cons h.symm Walk.nil)).reverse = Walk.cons h R₁.reverse := by
          simp
        rw [hrev]
        refine ⟨(Walk.isTrail_cons _ _).2 ⟨hR₁.1, fun hm => hsnot ?_⟩, ?_, ?_⟩
        · rw [hEq, Walk.edges_append]
          exact List.mem_append_left _ hm
        · intro z hz
          rw [Walk.support_cons, List.mem_cons] at hz
          rcases hz with h0 | h0
          · rw [h0]; exact hwP
          · exact hR₁.2.1 z h0
        · exact (interior_cons_iff G _ _ _).2 ⟨hyB, hR₁.2.2⟩

omit [Fintype V] [DecidableEq V] [DecidableRel G.Adj] in
/-- A walk that is a ray from `x` to its start: the first step of a nonempty walk from `x`. -/
theorem exists_cons_of_ne {x u : V} (R : G.Walk x u) (h : x ≠ u) :
    ∃ (a : V) (ha : G.Adj x a) (S : G.Walk a u), R = Walk.cons ha S := by
  cases R with
  | nil => exact absurd rfl h
  | cons ha S => exact ⟨_, ha, S, rfl⟩

omit [Fintype V] [DecidableEq V] [DecidableRel G.Adj] in
/-- The two rays of a trail leaving `x` through distinct first steps: the two first neighbours
are different. -/
theorem ne_of_trail_append {x a c u v : V} (ha : G.Adj x a) (S : G.Walk a u) (hc : G.Adj x c)
    (T : G.Walk c v) (ht : ((Walk.cons ha S).reverse.append (Walk.cons hc T)).IsTrail) :
    a ≠ c := by
  intro hac
  subst hac
  have hn := ht.edges_nodup
  rw [Walk.edges_append] at hn
  have h1 : s(x, a) ∈ ((Walk.cons ha S).reverse).edges := by
    rw [Walk.edges_reverse]
    simp
  have h2 : s(x, a) ∈ (Walk.cons hc T).edges := by simp
  exact (List.nodup_append.1 hn).2.2 _ h1 _ h2 rfl

/-- Two threads through a common non-branch vertex `x` have the same support, or the support of
the second reversed. Each thread is split at `x` into two rays; `x` has exactly two `P`-neighbours,
and the rays are determined by their first steps. -/
theorem support_eq_or_reverse_of_mem {P : Finset V}
    (hP : ∀ v ∈ P, 2 ≤ innerDeg G P v ∧ innerDeg G P v ≤ 3)
    {u₁ v₁ u₂ v₂ : V} {q₁ : G.Walk u₁ v₁} {q₂ : G.Walk u₂ v₂}
    (h₁ : IsThread G P q₁) (h₂ : IsThread G P q₂) {x : V}
    (hx₁ : x ∈ q₁.support) (hx₂ : x ∈ q₂.support) (hxB : x ∉ branchSet G P) :
    q₁.support = q₂.support ∨ q₁.support = q₂.reverse.support := by
  have hxP : x ∈ P := h₁.inP x hx₁
  have hdeg : innerDeg G P x = 2 := innerDeg_eq_two G hP hxP hxB
  obtain ⟨R₁, R₁', e₁, hR₁, hR₁'⟩ :=
    exists_split G q₁ h₁.trail h₁.inP h₁.interior x hx₁ hxB
  obtain ⟨R₂, R₂', e₂, hR₂, hR₂'⟩ :=
    exists_split G q₂ h₂.trail h₂.inP h₂.interior x hx₂ hxB
  have hxu₁ : x ≠ u₁ := by
    rintro rfl
    exact hxB h₁.start
  have hxv₁ : x ≠ v₁ := by
    rintro rfl
    exact hxB h₁.finish
  have hxu₂ : x ≠ u₂ := by
    rintro rfl
    exact hxB h₂.start
  have hxv₂ : x ≠ v₂ := by
    rintro rfl
    exact hxB h₂.finish
  obtain ⟨a, ha, S, rfl⟩ := exists_cons_of_ne G R₁ hxu₁
  obtain ⟨c, hc, T, rfl⟩ := exists_cons_of_ne G R₁' hxv₁
  obtain ⟨b, hb, U, rfl⟩ := exists_cons_of_ne G R₂ hxu₂
  obtain ⟨d, hd, V', rfl⟩ := exists_cons_of_ne G R₂' hxv₂
  have hSh : IsTrailIn G P (branchSet G P) (Walk.cons ha S) := (isTrailIn_reverse_iff G _).1 hR₁
  have hUh : IsTrailIn G P (branchSet G P) (Walk.cons hb U) := (isTrailIn_reverse_iff G _).1 hR₂
  have ht₁ : ((Walk.cons ha S).reverse.append (Walk.cons hc T)).IsTrail := by
    rw [← e₁]; exact h₁.trail
  have ht₂ : ((Walk.cons hb U).reverse.append (Walk.cons hd V')).IsTrail := by
    rw [← e₂]; exact h₂.trail
  have hac : a ≠ c := ne_of_trail_append G ha S hc T ht₁
  have hbd : b ≠ d := ne_of_trail_append G hb U hd V' ht₂
  have hq₁ : q₁.support = (Walk.cons ha S).support.reverse ++ (Walk.cons hc T).support.tail := by
    rw [e₁, Walk.support_append, Walk.support_reverse]
  have hq₂ : q₂.reverse.support = (Walk.cons hd V').support.reverse ++ (Walk.cons hb U).support.tail := by
    rw [e₂, Walk.reverse_append, Walk.reverse_reverse, Walk.support_append, Walk.support_reverse]
  have hq₂s : q₂.support = (Walk.cons hb U).support.reverse ++ (Walk.cons hd V').support.tail := by
    rw [e₂, Walk.support_append, Walk.support_reverse]
  have haP : a ∈ P := hSh.2.1 a (by simp)
  have hcP : c ∈ P := hR₁'.2.1 c (by simp)
  have hbP : b ∈ P := hUh.2.1 b (by simp)
  have hdP : d ∈ P := hR₂'.2.1 d (by simp)
  have haN : a ∈ innerNbrs G P x := (mem_innerNbrs G).2 ⟨ha, haP⟩
  have hcN : c ∈ innerNbrs G P x := (mem_innerNbrs G).2 ⟨hc, hcP⟩
  have hbN : b ∈ innerNbrs G P x := (mem_innerNbrs G).2 ⟨hb, hbP⟩
  have hdN : d ∈ innerNbrs G P x := (mem_innerNbrs G).2 ⟨hd, hdP⟩
  -- the only P-neighbours of x are a and c
  have two : ∀ z ∈ innerNbrs G P x, z = a ∨ z = c := by
    intro z hz
    by_contra hcon
    simp only [not_or] at hcon
    exact hac (eq_of_mem_innerNbrs_of_card_two G hdeg hz haN hcN hcon.1 hcon.2)
  rcases two b hbN with hba | hbc
  · have hdc : d = c := by
      rcases two d hdN with hda | hdc
      · exact absurd (hba.trans hda.symm) hbd
      · exact hdc
    subst b
    subst d
    have e1 := support_eq_of_thread_suffix G hP S ha U hSh.1 hSh.2.1 hSh.2.2 h₁.start
      hUh.1 hUh.2.1 hUh.2.2 h₂.start
    have e2 := support_eq_of_thread_suffix G hP T hc V' hR₁'.1 hR₁'.2.1 hR₁'.2.2 h₁.finish
      hR₂'.1 hR₂'.2.1 hR₂'.2.2 h₂.finish
    have hq₂s' : q₂.support = (Walk.cons ha U).support.reverse ++ (Walk.cons hc V').support.tail := hq₂s
    left
    rw [hq₁, hq₂s', e1, e2]
  · rcases two d hdN with hda | hdc
    · subst b
      subst d
      have e1 := support_eq_of_thread_suffix G hP S ha V' hSh.1 hSh.2.1 hSh.2.2 h₁.start
        hR₂'.1 hR₂'.2.1 hR₂'.2.2 h₂.finish
      have e2 := support_eq_of_thread_suffix G hP T hc U hR₁'.1 hR₁'.2.1 hR₁'.2.2 h₁.finish
        hUh.1 hUh.2.1 hUh.2.2 h₂.start
      right
      rw [hq₁, hq₂, e1, e2]
    · exact absurd (hbc.trans hdc.symm) hbd

/-- Threads that are not equal up to reversal have no common non-branch vertex. -/
theorem not_mem_of_not_support_eq_or_reverse {P : Finset V}
    (hP : ∀ v ∈ P, 2 ≤ innerDeg G P v ∧ innerDeg G P v ≤ 3)
    {u₁ v₁ u₂ v₂ : V} {q₁ : G.Walk u₁ v₁} {q₂ : G.Walk u₂ v₂}
    (h₁ : IsThread G P q₁) (h₂ : IsThread G P q₂)
    (hne : ¬ (q₁.support = q₂.support ∨ q₁.support = q₂.reverse.support)) {x : V}
    (hx₁ : x ∈ q₁.support) (hx₂ : x ∈ q₂.support) : x ∈ branchSet G P := by
  by_contra hxB
  exact hne (support_eq_or_reverse_of_mem G hP h₁ h₂ hx₁ hx₂ hxB)

end SimpleGraph
