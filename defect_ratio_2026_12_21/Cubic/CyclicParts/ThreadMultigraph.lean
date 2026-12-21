module
public import Cubic.CyclicParts.ThreadDisjoint
public import Mathlib.Combinatorics.Graph.Basic
public import Mathlib.Data.Set.Finite.List

@[expose] public section

/-!
# The thread multigraph on the branch set

Leaf module for task S1 (suppression of degree-2 vertices, see `ThreadGraph`, `ThreadCount`,
`ThreadDisjoint`). Setting: `G` finite simple, `P` finite with every vertex of `P` of degree `2` or
`3` in `G[P]`, branch set `B = branchSet G P`.

* `ThreadWalk G P`: a thread together with its two ends, as a sigma type.
* `Thread G P`: threads identified up to reversal (quotient of `ThreadWalk G P` by
  `revT`). This is the edge type of the multigraph `H` on `B`.
* `threadGraph G P : Graph V (Thread G P)`: the library multigraph with vertex set `B`, where
  `IsLink t x y` means that the two ends of `t` are `x` and `y` (in either order).
* `thrInner t`: the interior length `s t` of a thread (its number of interior vertices, which is
  its number of edges minus one).

Proved here: the Graph axioms, finiteness of the vertex and edge sets, and `thrInner` is
well defined on classes. Not yet proved: cubicity `G.degree b = 3` for `b ∈ branchSet G P`
(needs the per-thread end count, see the ns notes), and the counting identity for `thrInner`.
-/

namespace SimpleGraph

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- Threads together with their ends: `⟨u, v, p, hp⟩` is a thread `p` from `u` to `v`. -/
abbrev ThreadWalk (P : Finset V) : Type _ := Σ u v : V, {p : G.Walk u v // IsThread G P p}

/-- Reversal of a thread walk: swap the ends and reverse the walk. -/
def revT {P : Finset V} (a : ThreadWalk G P) : ThreadWalk G P :=
  ⟨a.2.1, a.1, ⟨a.2.2.1.reverse, IsThread.reverse G a.2.2.2⟩⟩

theorem revT_revT {P : Finset V} (a : ThreadWalk G P) : revT G (revT G a) = a := by
  obtain ⟨u, v, p, hp⟩ := a
  simp [revT]

/-- Two thread walks are equivalent when one is the other or its reversal. -/
def threadSetoid (P : Finset V) : Setoid (ThreadWalk G P) where
  r a b := b = a ∨ b = revT G a
  iseqv := by
    refine ⟨fun a => Or.inl rfl, ?_, ?_⟩
    · intro a b h
      rcases h with h | h
      · exact Or.inl h.symm
      · exact Or.inr (by subst h; exact (revT_revT G a).symm)
    · intro a b c h1 h2
      rcases h1 with h1 | h1
      · subst h1; exact h2
      · subst h1
        rcases h2 with h2 | h2
        · exact Or.inr h2
        · exact Or.inl (by rw [h2, revT_revT])

/-- The index set of the thread multigraph: threads up to reversal. -/
def Thread (P : Finset V) : Type _ := Quotient (threadSetoid G P)

/-- The class of a thread walk. -/
def threadMk {P : Finset V} (a : ThreadWalk G P) : Thread G P := Quotient.mk (threadSetoid G P) a

/-- `t` has ends `x` and `y`: some representative runs from `x` to `y` or from `y` to `x`. -/
def IsLinkT (P : Finset V) (t : Thread G P) (x y : V) : Prop :=
  ∃ a : ThreadWalk G P, threadMk G a = t ∧ ((a.1 = x ∧ a.2.1 = y) ∨ (a.1 = y ∧ a.2.1 = x))

/-- The multigraph on the branch set: vertices `B`, one edge per thread. -/
def threadGraph (P : Finset V) : Graph V (Thread G P) where
  vertexSet := ↑(branchSet G P)
  IsLink := IsLinkT G P
  isLink_symm := by
    intro e _
    exact ⟨fun x y h => by
      obtain ⟨a, ha, h'⟩ := h
      exact ⟨a, ha, h'.elim Or.inr Or.inl⟩⟩
  eq_or_eq_of_isLink_of_isLink := by
    intro e x y v w hxy hvw
    obtain ⟨a, ha, h1⟩ := hxy
    obtain ⟨c, hc, h2⟩ := hvw
    have hac : c = a ∨ c = revT G a := Quotient.exact (ha.trans hc.symm)
    have key : (c.1 = a.1 ∧ c.2.1 = a.2.1) ∨ (c.1 = a.2.1 ∧ c.2.1 = a.1) := by
      rcases hac with rfl | rfl
      · exact Or.inl ⟨rfl, rfl⟩
      · exact Or.inr ⟨rfl, rfl⟩
    clear hac ha hc
    obtain ⟨u, v₀, p, hp⟩ := a
    obtain ⟨u', v', q, hq⟩ := c
    dsimp only at key h1 h2
    rcases h1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases h2 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      rcases key with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp
  left_mem_of_isLink := by
    intro e x y h
    obtain ⟨a, _, h'⟩ := h
    rcases h' with ⟨rfl, _⟩ | ⟨_, rfl⟩
    · exact Finset.mem_coe.2 a.2.2.2.start
    · exact Finset.mem_coe.2 a.2.2.2.finish

omit [Fintype V] [DecidableEq V] [DecidableRel G.Adj] in
theorem start_eq_of_support_eq {u v u' v' : V} {p : G.Walk u v} {q : G.Walk u' v'}
    (h : p.support = q.support) : u = u' := by
  have h1 : p.support.head? = some u := by rw [← Walk.cons_tail_support p, List.head?_cons]
  have h2 : q.support.head? = some u' := by rw [← Walk.cons_tail_support q, List.head?_cons]
  rw [h, h2] at h1
  exact (Option.some.inj h1).symm

omit [Fintype V] [DecidableEq V] [DecidableRel G.Adj] in
theorem end_eq_of_support_eq {u v u' v' : V} {p : G.Walk u v} {q : G.Walk u' v'}
    (h : p.support = q.support) : v = v' := by
  have h1 : p.support.getLast? = some v := by
    rw [List.getLast?_eq_some_getLast (Walk.support_ne_nil p), Walk.getLast_support]
  have h2 : q.support.getLast? = some v' := by
    rw [List.getLast?_eq_some_getLast (Walk.support_ne_nil q), Walk.getLast_support]
  rw [h, h2] at h1
  exact (Option.some.inj h1).symm

/-- A thread walk is determined by its support. -/
theorem threadWalk_eq_of_support_eq {P : Finset V} {u v u' v' : V} {p : G.Walk u v}
    {q : G.Walk u' v'} (hp : IsThread G P p) (hq : IsThread G P q) (h : p.support = q.support) :
    (⟨u, v, ⟨p, hp⟩⟩ : ThreadWalk G P) = ⟨u', v', ⟨q, hq⟩⟩ := by
  have hu := start_eq_of_support_eq G h
  have hv := end_eq_of_support_eq G h
  subst hu
  subst hv
  have hpq := Walk.ext_support h
  subst hpq
  rfl

theorem support_length_le {P : Finset V} (a : ThreadWalk G P) :
    a.2.2.1.support.length ≤ G.edgeFinset.card + 1 := by
  rw [Walk.length_support]
  have := a.2.2.2.trail.length_le_card_edgeFinset
  omega

instance finite_threadWalk (P : Finset V) : Finite (ThreadWalk G P) := by
  have : Finite {l : List V | l.length ≤ G.edgeFinset.card + 1} :=
    (List.finite_length_le (α := V) (n := G.edgeFinset.card + 1)).to_subtype
  refine Finite.of_injective
    (β := {l : List V | l.length ≤ G.edgeFinset.card + 1})
    (fun a => ⟨a.2.2.1.support, support_length_le G a⟩) ?_
  intro a b h
  obtain ⟨u, v, p, hp⟩ := a
  obtain ⟨u', v', q, hq⟩ := b
  exact threadWalk_eq_of_support_eq G hp hq (congrArg Subtype.val h)

instance finite_thread (P : Finset V) : Finite (Thread G P) :=
  Quotient.finite _

/-- Interior length `s t` of a thread: its number of interior vertices, i.e. its number of
edges minus one. Reversal preserves it. -/
def thrInner {P : Finset V} (t : Thread G P) : ℕ :=
  Quotient.lift (fun a : ThreadWalk G P => a.2.2.1.length - 1) (by
    intro a b h
    rcases h with h | h
    · rw [h]
    · rw [h]
      simp [revT]) t

theorem thrInner_threadMk {P : Finset V} (a : ThreadWalk G P) :
    thrInner G (threadMk G a) = a.2.2.1.length - 1 :=
  rfl

theorem threadGraph_isLink_iff {P : Finset V} (t : Thread G P) (x y : V) :
    (threadGraph G P).IsLink t x y ↔ IsLinkT G P t x y :=
  Iff.rfl

theorem threadGraph_vertexSet_finite (P : Finset V) : (threadGraph G P).vertexSet.Finite :=
  Set.toFinite _

theorem threadGraph_edgeSet_finite (P : Finset V) : (threadGraph G P).edgeSet.Finite :=
  Set.toFinite _

end SimpleGraph
