module

public import Cubic.Multigraph.EvenCycleCounts

@[expose] public section

/-!
# Positions of cycle edges along elementary cycles

For a walk `p : G.Walk x y` in a multigraph `G : Graph α β`, `p.tails` lists the start vertex of
each step and `p.edges` the edge of each step. Step `i` runs from `p.tails[i]` to the departure
`(p.tails ++ [y])[i + 1]`.

* `Graph.Walk.head_tails_getElem?`, `Graph.Walk.edges_getElem?_ends`: the position form of a step.
* `Graph.Walk.Cycle.tails_getElem?_inj`: a vertex occupies at most one departure position of an
  elementary cycle (its departure list is nodup).
* `Graph.Walk.Cycle.exists_tails_getElem?_of_inc`, `Graph.Walk.Cycle.tails_getElem?_index_of_inc`:
  a cycle edge at a vertex `v` gives a departure position of `v`, and the edge sits at that
  position or just before it (the wrap-around edge sits before position `0`).
* `Graph.Walk.Cycle.exists_partner_edge_of_even`: on a cycle of even length, the two cycle edges at a
  vertex sit at positions of different parity, and no other cycle edge meets the vertex.
* `Nat.exists_partner_index_of_even`, `Nat.partner_index_unique`: the index arithmetic behind it.

Membership of an edge of a cycle at a vertex in the vertex support is
`Graph.Walk.Cycle.inc_mem_vertexSupport` (`Cubic/Multigraph/CycleIncidence.lean`).
-/

namespace Nat

/-- Index arithmetic for an even cycle: a position `m` of a cycle of even length `n`, and a
position `t` that is `m` or the position just before `m` (cyclically), has a partner position `s`
of the other parity, which is again `m` or just before `m`. -/
theorem exists_partner_index_of_even {n m t : ℕ} (hn : Even n) (hm : m < n)
    (h : t = m ∨ t + 1 = m ∨ (t + 1 = n ∧ m = 0)) :
    ∃ s, s < n ∧ s ≠ t ∧ s % 2 ≠ t % 2 ∧ (s = m ∨ s + 1 = m ∨ (s + 1 = n ∧ m = 0)) := by
  have hn2 : n % 2 = 0 := Nat.even_iff.mp hn
  by_cases htm : t = m
  · by_cases hm0 : m = 0
    · exact ⟨n - 1, by omega, by omega, by omega, Or.inr (Or.inr ⟨by omega, by omega⟩)⟩
    · exact ⟨m - 1, by omega, by omega, by omega, Or.inr (Or.inl (by omega))⟩
  · exact ⟨m, hm, by omega, by omega, Or.inl rfl⟩

/-- Index arithmetic: at most two positions of a cycle vertex. If `s` and `t` are distinct positions
of the vertex `m`, every other position `u` of it is `t` or `s`. -/
theorem partner_index_unique {n m t s u : ℕ} (hts : s ≠ t)
    (ht : t = m ∨ t + 1 = m ∨ (t + 1 = n ∧ m = 0))
    (hs : s = m ∨ s + 1 = m ∨ (s + 1 = n ∧ m = 0))
    (hu : u = m ∨ u + 1 = m ∨ (u + 1 = n ∧ m = 0)) : u = t ∨ u = s := by
  omega

end Nat

namespace Graph

universe u v

variable {α : Type u} {β : Type v} {G : Graph α β}

namespace Walk

/-- The first departure of `tails ++ [end]` is the start of the walk. -/
theorem head_tails_getElem? {x y : α} (p : G.Walk x y) :
    (p.tails ++ [y])[0]? = some x := by
  cases p with
  | nil z => rfl
  | cons e h q => simp [Graph.Walk.tails]

/-- The `i`-th edge of a walk has its tail at position `i` and its head at position `i + 1` of
`tails ++ [end]`. -/
theorem edges_getElem?_ends {x y : α} (p : G.Walk x y) :
    ∀ (i : ℕ) (e : β), p.edges[i]? = some e →
      ∃ a b, p.tails[i]? = some a ∧ (p.tails ++ [y])[i + 1]? = some b ∧ G.IsLink e a b := by
  induction p with
  | nil z => intro i e h; simp [Graph.Walk.edges] at h
  | cons f h q ih =>
    intro i e hi
    cases i with
    | zero =>
      simp only [Graph.Walk.edges, List.getElem?_cons_zero, Option.some.injEq] at hi
      subst hi
      refine ⟨_, _, by simp [Graph.Walk.tails], ?_, h⟩
      simpa [Graph.Walk.tails] using head_tails_getElem? q
    | succ i =>
      simp only [Graph.Walk.edges, List.getElem?_cons_succ] at hi
      obtain ⟨a, b, ha, hb, hl⟩ := ih i e hi
      refine ⟨a, b, ?_, ?_, hl⟩
      · simpa [Graph.Walk.tails] using ha
      · simpa [Graph.Walk.tails] using hb

end Walk

namespace Walk.Cycle

/-- A vertex occupies at most one departure position of an elementary cycle: the departure list of
the cycle is nodup. -/
theorem tails_getElem?_inj (C : Graph.Walk.Cycle (G := G)) {i j : ℕ} {v : α}
    (hi : C.walk.tails[i]? = some v) (hj : C.walk.tails[j]? = some v) : i = j := by
  rw [List.getElem?_eq_some_iff] at hi hj
  obtain ⟨hi', hi⟩ := hi
  obtain ⟨hj', hj⟩ := hj
  exact (C.simple.getElem_inj_iff).mp (hi.trans hj.symm)

variable [DecidableEq β]

/-- The tail of a cycle edge at a vertex `v` is a departure position of `v`: an edge incident to
`v` starts or ends at `v`, and every end of a cycle edge is a departure vertex of the cycle. -/
theorem exists_tails_getElem?_of_inc (C : Graph.Walk.Cycle (G := G)) {e : β} {v : α}
    (he : e ∈ C.walk.edges) (hv : G.Inc e v) : ∃ m : ℕ, C.walk.tails[m]? = some v := by
  have ht : C.walk.edges.idxOf e < C.walk.edges.length := List.idxOf_lt_length_iff.mpr he
  have hget : C.walk.edges[C.walk.edges.idxOf e]? = some e := by
    rw [List.getElem?_eq_getElem ht, List.getElem_idxOf ht]
  obtain ⟨a, b, ha, hb, hl⟩ := C.walk.edges_getElem?_ends (C.walk.edges.idxOf e) e hget
  have hlen : C.walk.edges.length = C.walk.length := (Graph.length_edges' C.walk)
  rcases hv.eq_or_eq_of_isLink hl with h | h
  · exact ⟨C.walk.edges.idxOf e, by rw [h]; exact ha⟩
  · by_cases htn : C.walk.edges.idxOf e + 1 < C.walk.length
    · refine ⟨C.walk.edges.idxOf e + 1, ?_⟩
      rw [List.getElem?_append_left (by rw [Graph.length_tails]; omega)] at hb
      rw [h]; exact hb
    · refine ⟨0, ?_⟩
      have hbase : b = C.base := by
        have hteq : C.walk.edges.idxOf e + 1 = C.walk.tails.length := by
          rw [Graph.length_tails]; omega
        rw [hteq] at hb
        simp at hb
        exact hb.symm
      rw [h, hbase]
      exact Graph.tails_getElem?_zero C.walk C.nonempty

/-- Position of the vertex `v` among the departure vertices of a cycle, for a cycle edge `e` at `v`:
the position is in range and the edge is at that position, or just after it, or (for the position
`0`) the edge is the last one of the cycle. -/
theorem tails_getElem?_index_of_inc (C : Graph.Walk.Cycle (G := G)) {e : β} {v : α} {m : ℕ}
    (hmv : C.walk.tails[m]? = some v) (he : e ∈ C.walk.edges) (hv : G.Inc e v) :
    m < C.walk.length ∧ (C.walk.edges.idxOf e = m ∨ C.walk.edges.idxOf e + 1 = m ∨
      (C.walk.edges.idxOf e + 1 = C.walk.length ∧ m = 0)) := by
  have ht : C.walk.edges.idxOf e < C.walk.edges.length := List.idxOf_lt_length_iff.mpr he
  have hlen : C.walk.edges.length = C.walk.length := (Graph.length_edges' C.walk)
  have hget : C.walk.edges[C.walk.edges.idxOf e]? = some e := by
    rw [List.getElem?_eq_getElem ht, List.getElem_idxOf ht]
  obtain ⟨a, b, ha, hb, hl⟩ := C.walk.edges_getElem?_ends (C.walk.edges.idxOf e) e hget
  have hmlt : m < C.walk.length := by
    have := (List.getElem?_eq_some_iff.mp hmv).1
    rw [Graph.length_tails] at this
    exact this
  refine ⟨hmlt, ?_⟩
  rcases hv.eq_or_eq_of_isLink hl with h | h
  · left
    have ha' : C.walk.tails[C.walk.edges.idxOf e]? = some v := by rw [h]; exact ha
    exact tails_getElem?_inj C ha' hmv
  · by_cases htn : C.walk.edges.idxOf e + 1 < C.walk.length
    · right; left
      have hb' : C.walk.tails[C.walk.edges.idxOf e + 1]? = some v := by
        rw [List.getElem?_append_left (by rw [Graph.length_tails]; omega)] at hb
        rw [h]; exact hb
      exact tails_getElem?_inj C hb' hmv
    · right; right
      have hbase : v = C.base := by
        have hteq : C.walk.edges.idxOf e + 1 = C.walk.tails.length := by
          rw [Graph.length_tails]; omega
        rw [hteq] at hb
        simp at hb
        rw [h]
        exact hb.symm
      have h0 : C.walk.tails[0]? = some v := by
        rw [hbase]; exact Graph.tails_getElem?_zero C.walk C.nonempty
      refine ⟨by omega, (tails_getElem?_inj C h0 hmv).symm⟩

/-- **Position lemma.** On an elementary cycle of even length, the cycle edges at a vertex `v`
are exactly two, at positions of different parities. Every cycle edge at `v` is one of them. -/
theorem exists_partner_edge_of_even (C : Graph.Walk.Cycle (G := G)) (hn : Even C.walk.length)
    {e : β} {v : α} (he : e ∈ C.walk.edges) (hv : G.Inc e v) :
    ∃ f ∈ C.walk.edges, f ≠ e ∧ G.Inc f v ∧
      C.walk.edges.idxOf f % 2 ≠ C.walk.edges.idxOf e % 2 ∧
      ∀ g ∈ C.walk.edges, G.Inc g v → g = e ∨ g = f := by
  obtain ⟨m, hmv⟩ := exists_tails_getElem?_of_inc C he hv
  obtain ⟨hm, hD⟩ := tails_getElem?_index_of_inc C hmv he hv
  have hlen : C.walk.edges.length = C.walk.length := (Graph.length_edges' C.walk)
  obtain ⟨s, hs, hst, hsp, hsD⟩ := Nat.exists_partner_index_of_even hn hm hD
  have hsE : s < C.walk.edges.length := by rw [hlen]; exact hs
  obtain ⟨f, hfget⟩ : ∃ f, C.walk.edges[s]? = some f := ⟨_, List.getElem?_eq_getElem hsE⟩
  have hfmem : f ∈ C.walk.edges := List.mem_of_getElem? hfget
  have hfidx : C.walk.edges.idxOf f = s := by
    have h1 := List.Nodup.idxOf_getElem C.trail s hsE
    rw [List.getElem?_eq_getElem hsE] at hfget
    have hf' : C.walk.edges[s] = f := Option.some.inj hfget
    rw [← hf']
    exact h1
  obtain ⟨a, b, ha, hb, hl⟩ := C.walk.edges_getElem?_ends s f hfget
  have hfI : G.Inc f v := by
    rcases hsD with h | h | ⟨h1, h2⟩
    · -- the edge at `s = m` starts at `v`
      have hav : a = v := by
        rw [h] at ha
        exact Option.some.inj (ha.symm.trans hmv)
      exact ⟨b, by rw [← hav]; exact hl⟩
    · -- the edge at `s` ends at `m`, which is `v`
      have hbv : b = v := by
        rw [h] at hb
        rw [List.getElem?_append_left (by rw [Graph.length_tails]; omega)] at hb
        exact Option.some.inj (hb.symm.trans hmv)
      exact ⟨a, by rw [← hbv]; exact hl.symm⟩
    · -- the edge at `s = n - 1` ends at the base, which is `v` as `m = 0`
      have hbv : b = v := by
        have hteq : s + 1 = C.walk.tails.length := by
          rw [Graph.length_tails]; omega
        rw [hteq] at hb
        simp at hb
        have h0 : C.walk.tails[0]? = some v := by
          rw [h2] at hmv
          exact hmv
        have hv0 : v = C.base :=
          Option.some.inj (h0.symm.trans (Graph.tails_getElem?_zero C.walk C.nonempty))
        rw [hv0]
        exact hb.symm
      exact ⟨a, by rw [← hbv]; exact hl.symm⟩
  refine ⟨f, hfmem, ?_, hfI, ?_, ?_⟩
  · intro hfe
    apply hst
    rw [← hfidx, hfe]
  · rw [hfidx]; exact hsp
  · intro g hg hgI
    obtain ⟨m', hm'⟩ := exists_tails_getElem?_of_inc C hg hgI
    obtain ⟨-, hD'⟩ := tails_getElem?_index_of_inc C hm' hg hgI
    have hmm' : m' = m := tails_getElem?_inj C hm' hmv
    subst hmm'
    have hu := Nat.partner_index_unique hst hD hsD hD'
    have hgE : C.walk.edges[C.walk.edges.idxOf g]? = some g := by
      rw [List.getElem?_eq_getElem (List.idxOf_lt_length_iff.mpr hg)]
      exact congrArg some (List.getElem_idxOf _)
    have heE : C.walk.edges[C.walk.edges.idxOf e]? = some e := by
      rw [List.getElem?_eq_getElem (List.idxOf_lt_length_iff.mpr he)]
      exact congrArg some (List.getElem_idxOf _)
    rcases hu with hu | hu
    · left
      rw [hu] at hgE
      exact (Option.some.inj (heE.symm.trans hgE)).symm
    · right
      rw [hu] at hgE
      exact (Option.some.inj (hfget.symm.trans hgE)).symm

end Walk.Cycle

end Graph
