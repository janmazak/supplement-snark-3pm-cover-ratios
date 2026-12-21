module
public import Mathlib.Combinatorics.SimpleGraph.Paths
public import Mathlib.Combinatorics.SimpleGraph.Walk.Decomp

@[expose] public section

/-!
# Arcs and chords of a shortest cycle

A shortest cycle `c` of a simple graph `G` (no cycle of `G` is shorter) splits into two arcs between
any two distinct vertices of `c` (`exists_arcs`). Two consequences are used for cubic graphs:

* `adj_mem_edges_of_isShortestCycle`: two adjacent vertices of `c` are consecutive on `c`
  (a chord would close a cycle shorter than `c`);
* `false_of_two_outside_neighbours`: when `c` has length at least `5`, no vertex outside `c`
  has two distinct neighbours on `c`.

`card_support_toFinset_of_isCycle` identifies the vertex set of a cycle with its length.
-/

namespace SimpleGraph

open Walk

variable {V : Type*} [DecidableEq V] {G : SimpleGraph V}

/-- A shortest cycle: a cycle of `G` no longer than any cycle of `G`. -/
def IsShortestCycle {v : V} (c : G.Walk v v) : Prop :=
  c.IsCycle ∧ ∀ {w : V} (d : G.Walk w w), d.IsCycle → c.length ≤ d.length

/-- The two arcs of a cycle between distinct vertices `x` and `y`: a path from `x` to `y` and a
path from `y` back to `x`, of total length `c.length`, inside `c`. -/
theorem exists_arcs {v : V} {c : G.Walk v v} (hc : c.IsCycle) {x y : V} (hxy : x ≠ y)
    (hx : x ∈ c.support) (hy : y ∈ c.support) :
    ∃ (p : G.Walk x y) (q : G.Walk y x), p.IsPath ∧ q.IsPath ∧
      p.length + q.length = c.length ∧
      (∀ e ∈ p.edges, e ∈ c.edges) ∧ (∀ e ∈ q.edges, e ∈ c.edges) ∧
      (∀ z ∈ p.support, z ∈ c.support) ∧ (∀ z ∈ q.support, z ∈ c.support) := by
  have hdc : (c.rotate x hx).IsCycle := (isCycle_rotate hx).mpr hc
  have hyd : y ∈ (c.rotate x hx).support := (mem_support_rotate_iff c x hx).mpr hy
  have hsplit := congrArg Walk.length (take_spec (c.rotate x hx) hyd)
  rw [length_append, length_rotate] at hsplit
  have hp : ((c.rotate x hx).takeUntil y hyd).IsPath := hdc.isPath_takeUntil hyd
  have hcyc : (((c.rotate x hx).takeUntil y hyd).append
      ((c.rotate x hx).dropUntil y hyd)).IsCycle := by
    rw [take_spec]
    exact hdc
  have hq : ((c.rotate x hx).dropUntil y hyd).IsPath :=
    hcyc.isPath_of_append_right (not_nil_of_ne hxy)
  refine ⟨_, _, hp, hq, by omega, ?_, ?_, ?_, ?_⟩
  · intro e he
    exact (rotate_edges c x hx).mem_iff.mp (edges_takeUntil_subset_edges _ hyd he)
  · intro e he
    exact (rotate_edges c x hx).mem_iff.mp (edges_dropUntil_subset_edges _ hyd he)
  · intro z hz
    exact (mem_support_rotate_iff c x hx).mp (support_takeUntil_subset_support _ hyd hz)
  · intro z hz
    exact (mem_support_rotate_iff c x hx).mp (support_dropUntil_subset_support _ hyd hz)

/-- Two adjacent vertices of a shortest cycle are consecutive on it: the edge between them is an
edge of the cycle. -/
theorem adj_mem_edges_of_isShortestCycle {v : V} {c : G.Walk v v} (hc : IsShortestCycle c)
    {x y : V} (hx : x ∈ c.support) (hy : y ∈ c.support) (hxy : G.Adj x y) :
    s(x, y) ∈ c.edges := by
  by_contra hn
  obtain ⟨p, q, hp, hq, hl, hpe, hqe, -, -⟩ := exists_arcs hc.1 hxy.ne hx hy
  have h1 : c.length ≤ q.length + 1 := by
    have hcy : (cons hxy q).IsCycle :=
      (cons_isCycle_iff q hxy).mpr ⟨hq, fun h => hn (hqe _ h)⟩
    simpa using hc.2 _ hcy
  have h2 : c.length ≤ p.length + 1 := by
    have hcy : (cons hxy.symm p).IsCycle :=
      (cons_isCycle_iff p hxy.symm).mpr ⟨hp, fun h => hn (by rw [Sym2.eq_swap]; exact hpe _ h)⟩
    simpa using hc.2 _ hcy
  have h3 := hc.1.three_le_length
  omega

omit [DecidableEq V] in
/-- A path from `y` to `x` avoiding `w`, together with two neighbours `x` and `y` of `w`, closes to
a cycle through `w` of length `q.length + 2`. -/
theorem exists_cycle_via_outside {x y w : V} (q : G.Walk y x) (hq : q.IsPath) (hw : w ∉ q.support)
    (hxy : x ≠ y) (hxw : G.Adj x w) (hwy : G.Adj w y) :
    ∃ d : G.Walk x x, d.IsCycle ∧ d.length = q.length + 2 := by
  refine ⟨cons hxw (cons hwy q), ?_, by simp⟩
  rw [cons_isCycle_iff]
  refine ⟨?_, ?_⟩
  · rw [cons_isPath_iff]
    exact ⟨hq, hw⟩
  · simp only [edges_cons, List.mem_cons, not_or]
    refine ⟨?_, fun h => hw (q.snd_mem_support_of_mem_edges h)⟩
    intro h
    rw [Sym2.eq_iff] at h
    rcases h with ⟨h1, _⟩ | ⟨h1, _⟩
    · exact hxw.ne h1
    · exact hxy h1

/-- On a shortest cycle of length at least `5`, no vertex outside the cycle has two neighbours on
the cycle. -/
theorem false_of_two_outside_neighbours {v : V} {c : G.Walk v v} (hc : IsShortestCycle c)
    (h5 : 5 ≤ c.length) {x y w : V} (hx : x ∈ c.support) (hy : y ∈ c.support)
    (hw : w ∉ c.support) (hxy : x ≠ y) (hxw : G.Adj x w) (hyw : G.Adj y w) : False := by
  obtain ⟨p, q, hp, hq, hl, -, -, hps, hqs⟩ := exists_arcs hc.1 hxy hx hy
  obtain ⟨d1, hd1, hl1⟩ :=
    exists_cycle_via_outside q hq (fun h => hw (hqs w h)) hxy hxw hyw.symm
  obtain ⟨d2, hd2, hl2⟩ :=
    exists_cycle_via_outside p.reverse hp.reverse
      (fun h => hw (hps w (by simpa using h))) hxy hxw hyw.symm
  have e1 := hc.2 d1 hd1
  have e2 := hc.2 d2 hd2
  simp only [length_reverse] at hl2
  omega

/-- The vertex set of a cycle has as many elements as the cycle has edges. -/
theorem card_support_toFinset_of_isCycle {v : V} {c : G.Walk v v} (hc : c.IsCycle) :
    c.support.toFinset.card = c.length := by
  have hv : v ∈ c.support.tail := c.end_mem_tail_support hc.not_nil
  have hsc : c.support = v :: c.support.tail := c.cons_tail_support.symm
  have h1 : c.support.toFinset = c.support.tail.toFinset := by
    ext u
    simp only [List.mem_toFinset]
    constructor
    · intro hu
      rw [hsc, List.mem_cons] at hu
      rcases hu with rfl | hu
      · exact hv
      · exact hu
    · intro hu
      rw [hsc]
      exact List.mem_cons_of_mem _ hu
  rw [h1, List.toFinset_card_of_nodup hc.support_nodup]
  simp [length_support]

end SimpleGraph
