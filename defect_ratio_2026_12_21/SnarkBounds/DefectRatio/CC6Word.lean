module

public import SnarkBounds.DefectRatio.PetersenCOddFactors
public import SnarkBounds.DefectRatio.CC6Unit
public import SnarkBounds.SmallCuts.Model
public import SnarkBounds.GraphProperties
public import Cubic.GraphData
public import Cubic.Basic

@[expose] public section

/-!
# Open blocks `P_6` (`118`), `N_6` (`58`) and circular word graphs `G(W)` (`sec:cc6`)

Defines the two `6`-poles `P_6` (`118` vertices, `174` internal links) and
`N_6` (`58` vertices, `84` internal links) by Lukot'ka et al. cycle superposition
along `C_6 = (1, 2, 3, 8, 5, 0)` in the Petersen graph and `(0, 2, 1)` in `K_4`,
together with the circular composition `cc6WordGraph W` (`G(W)`) for any nonempty
word `W : Fin k -> CC6Letter`, cubicity, vertex count `118 * a + 58 * b`,
and the `SmallCutComposition` structure with `m = 3` edges per junction.
-/

namespace SnarkBounds.DefectRatio

open Finset SimpleGraph Cubic.GraphData

/-- Alphabet `{P_6, N_6}` for the `[58/59, 1)` cyclic-`6` family. -/
inductive CC6Letter
  | P
  | N
  deriving DecidableEq, Repr

instance : Fintype CC6Letter where
  elems := {.P, .N}
  complete x := by cases x <;> simp

/-- Order of one block (`118` for `P_6`, `58` for `N_6`). -/
def cc6PoleSize : CC6Letter → Nat
  | .P => 118
  | .N => 58

/-- Distinguished `6`-cycle `(1, 2, 3, 8, 5, 0)` in `Cubic.Petersen.graph`. -/
def p6CycleVert : Fin 6 → Nat
  | 0 => 1
  | 1 => 2
  | 2 => 3
  | 3 => 8
  | 4 => 5
  | 5 => 0

/-- Distinguished `3`-cycle `(0, 2, 1)` in `K_4`. -/
def n6CycleVert : Fin 3 → Nat
  | 0 => 0
  | 1 => 2
  | 2 => 1

/-- Non-cycle Petersen links `(3,4), (0,4), (1,6), (2,7), (4,9), (5,7), (7,9), (6,9), (6,8)`. -/
def p6BaseEdges : List (Nat × Nat) :=
  [(3, 4), (0, 4), (1, 6), (2, 7), (4, 9), (5, 7), (7, 9), (6, 9), (6, 8)]

/-- Non-cycle `K_4` links `(0,3), (1,3), (2,3)`. -/
def n6BaseEdges : List (Nat × Nat) :=
  [(0, 3), (1, 3), (2, 3)]

def superBlockEdges (bn r : Nat) (cyc : Fin r → Nat)
    (baseEs : List (Nat × Nat)) : List (Nat × Nat) :=
  let yEs := (List.finRange r).flatMap fun q =>
    (SnarkBounds.cc6YEdgePairs.map fun e => (bn + 18 * q.val + e.1, bn + 18 * q.val + e.2)) ++
    [(bn + 18 * q.val + 13, cyc q)]
  let joinEs := (List.finRange r).flatMap fun q =>
    if h : q.val + 1 < r then
      let q' : Fin r := ⟨q.val + 1, h⟩
      [ (bn + 18 * q.val + 0, bn + 18 * q'.val + 9),
        (bn + 18 * q.val + 1, bn + 18 * q'.val + 12),
        (bn + 18 * q.val + 14, cyc q') ]
    else []
  baseEs ++ yEs ++ joinEs

/-- All `174` internal links of `P_6` on `Fin 118`. -/
def p6Links : List (Nat × Nat) :=
  superBlockEdges 10 6 p6CycleVert p6BaseEdges

/-- All `84` internal links of `N_6` on `Fin 58`. -/
def n6Links : List (Nat × Nat) :=
  superBlockEdges 4 3 n6CycleVert n6BaseEdges

theorem p6Links_length : p6Links.length = 174 := by decide +kernel
theorem n6Links_length : n6Links.length = 84 := by decide +kernel

def p6LinkEnds (i : Fin 174) : Fin 118 × Fin 118 :=
  let e := p6Links.get (Fin.cast p6Links_length.symm i)
  (Fin.ofNat 118 e.1, Fin.ofNat 118 e.2)

def n6LinkEnds (i : Fin 84) : Fin 58 × Fin 58 :=
  let e := n6Links.get (Fin.cast n6Links_length.symm i)
  (Fin.ofNat 58 e.1, Fin.ofNat 58 e.2)

def p6EdgesFinset : Finset (Sym2 (Fin 118)) :=
  ((List.finRange 174).map fun i => s((p6LinkEnds i).1, (p6LinkEnds i).2)).toFinset

def n6EdgesFinset : Finset (Sym2 (Fin 58)) :=
  ((List.finRange 84).map fun i => s((n6LinkEnds i).1, (n6LinkEnds i).2)).toFinset

/-- Internal link graph of the `118`-vertex block `P_6`. -/
def p6Graph : SimpleGraph (Fin 118) := graphOfEdgeFinset p6EdgesFinset

/-- Internal link graph of the `58`-vertex block `N_6`. -/
def n6Graph : SimpleGraph (Fin 58) := graphOfEdgeFinset n6EdgesFinset

instance : DecidableRel p6Graph.Adj := graphOfEdgeFinsetDecidableAdj p6EdgesFinset
instance : DecidableRel n6Graph.Adj := graphOfEdgeFinsetDecidableAdj n6EdgesFinset

def canonPairNat (N : Nat) (e : Nat × Nat) : Nat :=
  min e.1 e.2 * N + max e.1 e.2

theorem map_sym2_nodup_of_canon {N : Nat} [NeZero N] {es : List (Nat × Nat)}
    (hbnd : ∀ e ∈ es, e.1 < N ∧ e.2 < N ∧ e.1 ≠ e.2)
    (hnd : (es.map (canonPairNat N)).Nodup) :
    (es.map fun e => s(Fin.ofNat N e.1, Fin.ofNat N e.2)).Nodup := by
  induction es with
  | nil => simp
  | cons hd tl ih =>
    simp only [List.map_cons, List.nodup_cons] at hnd ⊢
    refine ⟨fun hmem => ?_, ih (fun e he => hbnd e (List.mem_cons_of_mem _ he)) hnd.2⟩
    rw [List.mem_map] at hmem
    obtain ⟨e, he_tl, he_eq⟩ := hmem
    have hhd := hbnd hd List.mem_cons_self
    have he := hbnd e (List.mem_cons_of_mem _ he_tl)
    have h12 : (hd.1 = e.1 ∧ hd.2 = e.2) ∨ (hd.1 = e.2 ∧ hd.2 = e.1) := by
      rcases Sym2.eq_iff.mp he_eq with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · left
        have h1v := congrArg Fin.val h1
        have h2v := congrArg Fin.val h2
        simp only [Fin.val_ofNat] at h1v h2v
        rw [Nat.mod_eq_of_lt he.1, Nat.mod_eq_of_lt hhd.1] at h1v
        rw [Nat.mod_eq_of_lt he.2.1, Nat.mod_eq_of_lt hhd.2.1] at h2v
        exact ⟨h1v.symm, h2v.symm⟩
      · right
        have h1v := congrArg Fin.val h1
        have h2v := congrArg Fin.val h2
        simp only [Fin.val_ofNat] at h1v h2v
        rw [Nat.mod_eq_of_lt he.1, Nat.mod_eq_of_lt hhd.2.1] at h1v
        rw [Nat.mod_eq_of_lt he.2.1, Nat.mod_eq_of_lt hhd.1] at h2v
        exact ⟨h2v.symm, h1v.symm⟩
    apply hnd.1
    rw [List.mem_map]
    refine ⟨e, he_tl, ?_⟩
    unfold canonPairNat
    rcases h12 with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [h1, h2]
    · rw [h1, h2, min_comm, max_comm]

private theorem edgesFinset_eq_map_toFinset {N m : Nat} [NeZero N]
    (es : List (Nat × Nat)) (hlen : es.length = m) :
    ((List.finRange m).map fun i =>
      let e := es.get (Fin.cast hlen.symm i)
      s(Fin.ofNat N e.1, Fin.ofNat N e.2)).toFinset =
    (es.map fun e => s(Fin.ofNat N e.1, Fin.ofNat N e.2)).toFinset := by
  congr 1
  subst hlen
  refine List.ext_get (by simp) fun i _ _ => by simp

theorem p6EdgesFinset_eq_map :
    p6EdgesFinset = (p6Links.map fun e => s(Fin.ofNat 118 e.1, Fin.ofNat 118 e.2)).toFinset :=
  edgesFinset_eq_map_toFinset p6Links p6Links_length

theorem n6EdgesFinset_eq_map :
    n6EdgesFinset = (n6Links.map fun e => s(Fin.ofNat 58 e.1, Fin.ofNat 58 e.2)).toFinset :=
  edgesFinset_eq_map_toFinset n6Links n6Links_length

theorem p6Links_bnd : ∀ e ∈ p6Links, e.1 < 118 ∧ e.2 < 118 ∧ e.1 ≠ e.2 := by
  have h : p6Links.all (fun e => decide (e.1 < 118 ∧ e.2 < 118 ∧ e.1 ≠ e.2)) = true := by decide +kernel
  exact fun e he => of_decide_eq_true (List.all_eq_true.mp h e he)

theorem n6Links_bnd : ∀ e ∈ n6Links, e.1 < 58 ∧ e.2 < 58 ∧ e.1 ≠ e.2 := by
  have h : n6Links.all (fun e => decide (e.1 < 58 ∧ e.2 < 58 ∧ e.1 ≠ e.2)) = true := by decide +kernel
  exact fun e he => of_decide_eq_true (List.all_eq_true.mp h e he)

theorem p6Links_nodup : (p6Links.map (canonPairNat 118)).Nodup := by decide +kernel
theorem n6Links_nodup : (n6Links.map (canonPairNat 58)).Nodup := by decide +kernel

theorem p6Graph_edgeFinset : p6Graph.edgeFinset = p6EdgesFinset :=
  graphOfEdgeFinset_edgeFinset _ (by decide +kernel)

theorem n6Graph_edgeFinset : n6Graph.edgeFinset = n6EdgesFinset :=
  graphOfEdgeFinset_edgeFinset _ (by decide +kernel)

def cc6PoleGraph : (L : CC6Letter) → SimpleGraph (Fin (cc6PoleSize L))
  | .P => p6Graph
  | .N => n6Graph

instance (L : CC6Letter) : DecidableRel (cc6PoleGraph L).Adj :=
  match L with
  | .P => inferInstanceAs (DecidableRel p6Graph.Adj)
  | .N => inferInstanceAs (DecidableRel n6Graph.Adj)

/-- Left connector end-vertices `(Y_0[9], Y_0[12], u_0)`. -/
def cc6Left : (L : CC6Letter) → Fin 3 → Fin (cc6PoleSize L)
  | .P, 0 => (19 : Fin 118)
  | .P, 1 => (22 : Fin 118)
  | .P, 2 => (1 : Fin 118)
  | .N, 0 => (13 : Fin 58)
  | .N, 1 => (16 : Fin 58)
  | .N, 2 => (0 : Fin 58)

/-- Right connector end-vertices `(Y_{r-1}[0], Y_{r-1}[1], Y_{r-1}[14])`. -/
def cc6Right : (L : CC6Letter) → Fin 3 → Fin (cc6PoleSize L)
  | .P, 0 => (100 : Fin 118)
  | .P, 1 => (101 : Fin 118)
  | .P, 2 => (114 : Fin 118)
  | .N, 0 => (40 : Fin 58)
  | .N, 1 => (41 : Fin 58)
  | .N, 2 => (54 : Fin 58)

/-- All `6` terminal indices (`0..2` left, `3..5` right) of block `L`. -/
def cc6TerminalVert (L : CC6Letter) : Fin 6 → Fin (cc6PoleSize L)
  | 0 => cc6Left L 0
  | 1 => cc6Left L 1
  | 2 => cc6Left L 2
  | 3 => cc6Right L 0
  | 4 => cc6Right L 1
  | 5 => cc6Right L 2

theorem cc6TerminalVert_injective (L : CC6Letter) :
    Function.Injective (cc6TerminalVert L) := by
  intro a b h
  cases L <;> fin_cases a <;> fin_cases b <;> first | rfl | cases h

private theorem degree_graphOfEdgeFinset_eq_countP {N : Nat} [NeZero N]
    (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    (es : List (Nat × Nat))
    (hbnd : ∀ e ∈ es, e.1 < N ∧ e.2 < N ∧ e.1 ≠ e.2)
    (hnd : (es.map (canonPairNat N)).Nodup)
    (E : Finset (Sym2 (Fin N)))
    (hG : G = graphOfEdgeFinset E)
    (hE : E = (es.map fun e => s(Fin.ofNat N e.1, Fin.ofNat N e.2)).toFinset)
    (u : Fin N) [Fintype ↑(G.neighborSet u)] :
    G.degree u = es.countP fun e => e.1 == u.val || e.2 == u.val := by
  have hadj_iff : ∀ v w : Fin N, G.Adj v w ↔ v ≠ w ∧ s(v, w) ∈ E := by
    intro v w
    rw [hG, graphOfEdgeFinset, SimpleGraph.fromRel_adj]
    constructor
    · rintro ⟨hne, h | h⟩
      · exact ⟨hne, h⟩
      · exact ⟨hne, by rwa [Sym2.eq_swap] at h⟩
    · rintro ⟨hne, h⟩
      exact ⟨hne, Or.inl h⟩
  have hmap : (G.neighborFinset u).card = (E.filter fun e => u ∈ e).card := by
    refine Finset.card_bij (fun w _ => s(u, w)) ?_ ?_ ?_
    · intro w hw
      rw [SimpleGraph.mem_neighborFinset, hadj_iff] at hw
      exact Finset.mem_filter.mpr ⟨hw.2, Sym2.mem_mk_left u w⟩
    · intro w1 _ w2 _ h
      rcases Sym2.eq_iff.mp h with ⟨_, h2⟩ | ⟨rfl, rfl⟩
      · exact h2
      · rfl
    · intro e he
      rw [Finset.mem_filter] at he
      obtain ⟨heE, hue⟩ := he
      induction e using Sym2.ind with | _ a b =>
      have hab : a ≠ b := by
        intro hab; subst hab
        have heE' := heE
        rw [hE, List.mem_toFinset, List.mem_map] at heE'
        obtain ⟨p, hp, hp_eq⟩ := heE'
        have hpb := hbnd p hp
        rcases Sym2.eq_iff.mp hp_eq with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
          (have h1v := congrArg Fin.val h1
           have h2v := congrArg Fin.val h2
           simp only [Fin.val_ofNat] at h1v h2v
           rw [Nat.mod_eq_of_lt hpb.1] at h1v
           rw [Nat.mod_eq_of_lt hpb.2.1] at h2v
           exact hpb.2.2 (h1v.trans h2v.symm))
      simp only [Sym2.mem_iff] at hue
      rcases hue with rfl | rfl
      · exact ⟨b, (SimpleGraph.mem_neighborFinset G u b).mpr ((hadj_iff u b).mpr ⟨hab, heE⟩), rfl⟩
      · exact ⟨a, (SimpleGraph.mem_neighborFinset G u a).mpr ((hadj_iff u a).mpr
          ⟨hab.symm, by simpa [Sym2.eq_swap] using heE⟩), Sym2.eq_swap⟩
  rw [← SimpleGraph.card_neighborFinset_eq_degree, hmap]
  have hfilt : E.filter (fun e => u ∈ e) =
      ((es.filter fun e => e.1 == u.val || e.2 == u.val).map
        fun e => s(Fin.ofNat N e.1, Fin.ofNat N e.2)).toFinset := by
    rw [hE]
    ext e
    simp only [Finset.mem_filter, List.mem_toFinset, List.mem_map]
    constructor
    · rintro ⟨⟨p, hp, rfl⟩, hu⟩
      refine ⟨p, List.mem_filter.mpr ⟨hp, ?_⟩, rfl⟩
      have hpb := hbnd p hp
      simp only [Sym2.mem_iff, Fin.ext_iff, Fin.val_ofNat] at hu
      rw [Nat.mod_eq_of_lt hpb.1, Nat.mod_eq_of_lt hpb.2.1] at hu
      simp only [Bool.or_eq_true, beq_iff_eq]
      exact hu.imp Eq.symm Eq.symm
    · rintro ⟨p, hp, rfl⟩
      rw [List.mem_filter] at hp
      have hpb := hbnd p hp.1
      refine ⟨⟨p, hp.1, rfl⟩, ?_⟩
      simp only [Bool.or_eq_true, beq_iff_eq] at hp
      simp only [Sym2.mem_iff, Fin.ext_iff, Fin.val_ofNat]
      rw [Nat.mod_eq_of_lt hpb.1, Nat.mod_eq_of_lt hpb.2.1]
      exact hp.2.elim (fun h => Or.inl h.symm) (fun h => Or.inr h.symm)
  rw [hfilt, List.toFinset_card_of_nodup]
  · rw [List.length_map, List.countP_eq_length_filter]
  · exact map_sym2_nodup_of_canon (fun e he => hbnd e (List.mem_filter.mp he).1)
      (hnd.sublist (List.filter_sublist.map (canonPairNat N)))

private theorem p6Graph_degree_terminal (u : Fin (cc6PoleSize .P)) :
    (cc6PoleGraph .P).degree u =
      if decide (u.val = 19 ∨ u.val = 22 ∨ u.val = 1 ∨ u.val = 100 ∨ u.val = 101 ∨ u.val = 114) then 2 else 3 := by
  have hp : ∀ v : Fin 118, p6Graph.degree v =
      if decide (v.val = 19 ∨ v.val = 22 ∨ v.val = 1 ∨ v.val = 100 ∨ v.val = 101 ∨ v.val = 114) then 2 else 3 := by
    intro v
    rw [degree_graphOfEdgeFinset_eq_countP p6Graph p6Links p6Links_bnd p6Links_nodup p6EdgesFinset rfl p6EdgesFinset_eq_map v]
    have h : (List.range 118).all (fun x =>
        decide ((p6Links.countP fun e => e.1 == x || e.2 == x) =
          if decide (x = 19 ∨ x = 22 ∨ x = 1 ∨ x = 100 ∨ x = 101 ∨ x = 114) then 2 else 3)) = true := by
      decide +kernel
    exact of_decide_eq_true (List.all_eq_true.mp h v.val (List.mem_range.mpr v.isLt))
  exact hp u

private theorem n6Graph_degree_terminal (u : Fin (cc6PoleSize .N)) :
    (cc6PoleGraph .N).degree u =
      if decide (u.val = 13 ∨ u.val = 16 ∨ u.val = 0 ∨ u.val = 40 ∨ u.val = 41 ∨ u.val = 54) then 2 else 3 := by
  have hn : ∀ v : Fin 58, n6Graph.degree v =
      if decide (v.val = 13 ∨ v.val = 16 ∨ v.val = 0 ∨ v.val = 40 ∨ v.val = 41 ∨ v.val = 54) then 2 else 3 := by
    intro v
    rw [degree_graphOfEdgeFinset_eq_countP n6Graph n6Links n6Links_bnd n6Links_nodup n6EdgesFinset rfl n6EdgesFinset_eq_map v]
    have h : (List.range 58).all (fun x =>
        decide ((n6Links.countP fun e => e.1 == x || e.2 == x) =
          if decide (x = 13 ∨ x = 16 ∨ x = 0 ∨ x = 40 ∨ x = 41 ∨ x = 54) then 2 else 3)) = true := by
      decide +kernel
    exact of_decide_eq_true (List.all_eq_true.mp h v.val (List.mem_range.mpr v.isLt))
  exact hn u

theorem cc6PoleGraph_degree_iff (L : CC6Letter) (v : Fin (cc6PoleSize L)) :
    (cc6PoleGraph L).degree v =
      if ∃ j : Fin 6, cc6TerminalVert L j = v then 2 else 3 := by
  classical
  have hexP : ∀ u : Fin 118,
      (∃ j : Fin 6, cc6TerminalVert .P j = u) ↔
        (u.val = 19 ∨ u.val = 22 ∨ u.val = 1 ∨ u.val = 100 ∨ u.val = 101 ∨ u.val = 114) := by
    intro u
    constructor
    · rintro ⟨j, rfl⟩
      fin_cases j <;> simp [cc6TerminalVert, cc6Left, cc6Right]
    · rintro (h | h | h | h | h | h)
      · exact ⟨0, Fin.ext h.symm⟩
      · exact ⟨1, Fin.ext h.symm⟩
      · exact ⟨2, Fin.ext h.symm⟩
      · exact ⟨3, Fin.ext h.symm⟩
      · exact ⟨4, Fin.ext h.symm⟩
      · exact ⟨5, Fin.ext h.symm⟩
  have hexN : ∀ u : Fin 58,
      (∃ j : Fin 6, cc6TerminalVert .N j = u) ↔
        (u.val = 13 ∨ u.val = 16 ∨ u.val = 0 ∨ u.val = 40 ∨ u.val = 41 ∨ u.val = 54) := by
    intro u
    constructor
    · rintro ⟨j, rfl⟩
      fin_cases j <;> simp [cc6TerminalVert, cc6Left, cc6Right]
    · rintro (h | h | h | h | h | h)
      · exact ⟨0, Fin.ext h.symm⟩
      · exact ⟨1, Fin.ext h.symm⟩
      · exact ⟨2, Fin.ext h.symm⟩
      · exact ⟨3, Fin.ext h.symm⟩
      · exact ⟨4, Fin.ext h.symm⟩
      · exact ⟨5, Fin.ext h.symm⟩
  cases L
  · rw [p6Graph_degree_terminal v]
    simp only [hexP v, decide_eq_true_eq]
  · rw [n6Graph_degree_terminal v]
    simp only [hexN v, decide_eq_true_eq]

private theorem not_adj_of_all {N : Nat} [NeZero N] (es : List (Nat × Nat))
    (hbnd : ∀ e ∈ es, e.1 < N ∧ e.2 < N ∧ e.1 ≠ e.2)
    (E : Finset (Sym2 (Fin N)))
    (hE : E = (es.map fun e => s(Fin.ofNat N e.1, Fin.ofNat N e.2)).toFinset)
    (u v : Fin N)
    (hok : es.all (fun e => !((e.1 == u.val && e.2 == v.val) || (e.1 == v.val && e.2 == u.val))) = true) :
    ¬ (graphOfEdgeFinset E).Adj u v := by
  intro hadj
  rw [graphOfEdgeFinset, SimpleGraph.fromRel_adj] at hadj
  have he : s(u, v) ∈ E := by
    rcases hadj with ⟨_, h | h⟩
    · exact h
    · simpa [Sym2.eq_swap] using h
  rw [hE, List.mem_toFinset, List.mem_map] at he
  obtain ⟨e, he_mem, he_eq⟩ := he
  have hpb := hbnd e he_mem
  have he_ok := List.all_eq_true.mp hok e he_mem
  simp only [Bool.not_eq_true', Bool.or_eq_false_eq_eq_false_and_eq_false,
    Bool.and_eq_false_iff, beq_eq_false_iff_ne] at he_ok
  rcases Sym2.eq_iff.mp he_eq with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · have h1v := congrArg Fin.val h1; have h2v := congrArg Fin.val h2
    simp only [Fin.val_ofNat] at h1v h2v
    rw [Nat.mod_eq_of_lt hpb.1] at h1v; rw [Nat.mod_eq_of_lt hpb.2.1] at h2v
    rcases he_ok.1 with h | h <;> [exact h h1v; exact h h2v]
  · have h1v := congrArg Fin.val h1; have h2v := congrArg Fin.val h2
    simp only [Fin.val_ofNat] at h1v h2v
    rw [Nat.mod_eq_of_lt hpb.1] at h1v; rw [Nat.mod_eq_of_lt hpb.2.1] at h2v
    rcases he_ok.2 with h | h <;> [exact h h1v; exact h h2v]

private theorem cc6Pole_not_adj_lr (L : CC6Letter) (l1 l2 : Fin 3) :
    ¬ (cc6PoleGraph L).Adj (cc6Left L l1) (cc6Right L l2) := by
  cases L
  · have h : (List.finRange 3).all (fun a => (List.finRange 3).all fun b =>
        p6Links.all fun e => !((e.1 == (cc6Left .P a).val && e.2 == (cc6Right .P b).val) ||
          (e.1 == (cc6Right .P b).val && e.2 == (cc6Left .P a).val))) = true := by decide +kernel
    change ¬ (graphOfEdgeFinset p6EdgesFinset).Adj _ _
    exact not_adj_of_all p6Links p6Links_bnd p6EdgesFinset p6EdgesFinset_eq_map _ _
      (List.all_eq_true.mp (List.all_eq_true.mp h l1 (List.mem_finRange l1)) l2 (List.mem_finRange l2))
  · have h : (List.finRange 3).all (fun a => (List.finRange 3).all fun b =>
        n6Links.all fun e => !((e.1 == (cc6Left .N a).val && e.2 == (cc6Right .N b).val) ||
          (e.1 == (cc6Right .N b).val && e.2 == (cc6Left .N a).val))) = true := by decide +kernel
    change ¬ (graphOfEdgeFinset n6EdgesFinset).Adj _ _
    exact not_adj_of_all n6Links n6Links_bnd n6EdgesFinset n6EdgesFinset_eq_map _ _
      (List.all_eq_true.mp (List.all_eq_true.mp h l1 (List.mem_finRange l1)) l2 (List.mem_finRange l2))

/-- Vertices of `G(W)` for a nonempty word `W : Fin k -> CC6Letter`. -/
abbrev CC6WordVertex {k : Nat} (W : Fin k → CC6Letter) :=
  (i : Fin k) × Fin (cc6PoleSize (W i))

private lemma cc6_snd_eq {k : Nat} {W : Fin k → CC6Letter} :
    ∀ {i j : Fin k} {u : Fin (cc6PoleSize (W i))} {v : Fin (cc6PoleSize (W j))}
    (hij : i = j), (⟨i, u⟩ : CC6WordVertex W) = ⟨j, v⟩ → u = hij ▸ v := by
  rintro i j u v rfl h
  exact eq_of_heq (Sigma.ext_iff.mp h).2

private lemma cc6_adj_rl_false {k : Nat} (W : Fin k → CC6Letter) :
    ∀ {i j : Fin k} (hij : i = j) (l1 l2 : Fin 3),
    ¬ (cc6PoleGraph (W i)).Adj (cc6Right (W i) l1) (hij ▸ cc6Left (W j) l2) := by
  rintro i j rfl l1 l2 h
  exact cc6Pole_not_adj_lr (W i) l2 l1 h.symm

private lemma cc6_adj_lr_false {k : Nat} (W : Fin k → CC6Letter) :
    ∀ {i j : Fin k} (hij : i = j) (l1 l2 : Fin 3),
    ¬ (cc6PoleGraph (W i)).Adj (cc6Left (W i) l1) (hij ▸ cc6Right (W j) l2) := by
  rintro i j rfl l1 l2 h
  exact cc6Pole_not_adj_lr (W i) l1 l2 h

private lemma cc6_right_eq_left_false {k : Nat} (W : Fin k → CC6Letter) :
    ∀ {i j : Fin k} (hij : i = j) (l1 l2 : Fin 3),
    cc6Right (W i) l1 ≠ hij ▸ cc6Left (W j) l2 := by
  rintro i j rfl l1 l2 h
  have htv := @cc6TerminalVert_injective (W i) ⟨3 + l1.val, by omega⟩ ⟨l2.val, by omega⟩
    (by fin_cases l1 <;> fin_cases l2 <;> exact h)
  have hval := congrArg Fin.val htv; dsimp at hval; omega

def cc6InternalRel {k : Nat} (W : Fin k → CC6Letter)
    (x y : CC6WordVertex W) : Prop :=
  ∃ h : x.1 = y.1, (cc6PoleGraph (W x.1)).Adj x.2 (h ▸ y.2)

def cc6JunctionRel {k : Nat} [NeZero k] (W : Fin k → CC6Letter)
    (x y : CC6WordVertex W) : Prop :=
  ∃ i : Fin k, ∃ lane : Fin 3,
    (x = ⟨i, cc6Right (W i) lane⟩ ∧ y = ⟨i + 1, cc6Left (W (i + 1)) lane⟩) ∨
    (y = ⟨i, cc6Right (W i) lane⟩ ∧ x = ⟨i + 1, cc6Left (W (i + 1)) lane⟩)

def cc6WordRel {k : Nat} [NeZero k] (W : Fin k → CC6Letter)
    (x y : CC6WordVertex W) : Prop :=
  cc6InternalRel W x y ∨ cc6JunctionRel W x y

instance cc6InternalRelDecidable {k : Nat} (W : Fin k → CC6Letter) :
    DecidableRel (cc6InternalRel W) := fun x y => by
  by_cases h : x.1 = y.1
  · apply decidable_of_iff ((cc6PoleGraph (W x.1)).Adj x.2 (h ▸ y.2))
    constructor
    · exact fun hadj => ⟨h, hadj⟩
    · rintro ⟨h', hadj⟩
      have hh : h' = h := Subsingleton.elim _ _
      simpa [hh] using hadj
  · exact isFalse (fun hex => h hex.1)

instance cc6JunctionRelDecidable {k : Nat} [NeZero k] (W : Fin k → CC6Letter) :
    DecidableRel (cc6JunctionRel W) := fun _ _ => by
  unfold cc6JunctionRel; infer_instance

instance cc6WordRelDecidable {k : Nat} [NeZero k] (W : Fin k → CC6Letter) :
    DecidableRel (cc6WordRel W) := fun _ _ => by
  unfold cc6WordRel; infer_instance

/-- The circular word graph `G(W)` over `{P_6, N_6}`. -/
def cc6WordGraph {k : Nat} [NeZero k] (W : Fin k → CC6Letter) :
    SimpleGraph (CC6WordVertex W) :=
  SimpleGraph.fromRel (cc6WordRel W)

instance cc6WordGraphDecidableAdj {k : Nat} [NeZero k] (W : Fin k → CC6Letter) :
    DecidableRel (cc6WordGraph W).Adj := fun x y => by
  change Decidable (x ≠ y ∧ (cc6WordRel W x y ∨ cc6WordRel W y x))
  infer_instance

theorem cc6WordGraph_adj_iff {k : Nat} [NeZero k] (W : Fin k → CC6Letter)
    (x y : CC6WordVertex W) :
    (cc6WordGraph W).Adj x y ↔ cc6InternalRel W x y ∨ cc6JunctionRel W x y := by
  rw [cc6WordGraph, SimpleGraph.fromRel_adj]
  constructor
  · rintro ⟨_, hxy | hyx⟩
    · exact hxy
    · rcases hyx with ⟨h1, hadj⟩ | ⟨i, lane, ⟨hy, hx⟩ | ⟨hx, hy⟩⟩
      · left; refine ⟨h1.symm, ?_⟩
        cases y; cases x; dsimp at h1 hadj; subst h1; exact hadj.symm
      · right; exact ⟨i, lane, Or.inr ⟨hy, hx⟩⟩
      · right; exact ⟨i, lane, Or.inl ⟨hx, hy⟩⟩
  · intro h
    refine ⟨?_, Or.inl h⟩
    intro heq; subst heq
    rcases h with ⟨_, hadj⟩ | ⟨i, lane, ⟨hx, hy⟩ | ⟨hy, hx⟩⟩
    · exact (cc6PoleGraph (W x.1)).loopless.irrefl _ hadj
    · have hfst : i = i + 1 := congrArg (fun z : CC6WordVertex W => z.1) (hx.symm.trans hy)
      have hv := cc6_snd_eq hfst (hx.symm.trans hy)
      exact cc6_right_eq_left_false W hfst lane lane hv
    · have hfst : i = i + 1 := congrArg (fun z : CC6WordVertex W => z.1) (hy.symm.trans hx)
      have hv := cc6_snd_eq hfst (hy.symm.trans hx)
      exact cc6_right_eq_left_false W hfst lane lane hv

/-- Number of `P_6` blocks in `W`. -/
def cc6CountP {k : Nat} (W : Fin k → CC6Letter) : Nat :=
  (univ.filter fun i : Fin k => W i = .P).card

/-- Number of `N_6` blocks in `W`. -/
def cc6CountN {k : Nat} (W : Fin k → CC6Letter) : Nat :=
  (univ.filter fun i : Fin k => W i = .N).card

theorem cc6CountP_add_countN {k : Nat} (W : Fin k → CC6Letter) :
    cc6CountP W + cc6CountN W = k := by
  have hpart : univ.filter (fun i : Fin k => W i = .P) ∪
      univ.filter (fun i : Fin k => W i = .N) = univ := by
    ext i; cases h : W i <;> simp [h]
  have hdisj : Disjoint (univ.filter fun i : Fin k => W i = .P)
      (univ.filter fun i : Fin k => W i = .N) := by
    rw [Finset.disjoint_left]
    intro i h1 h2
    simp only [mem_filter, mem_univ, true_and] at h1 h2
    rw [h1] at h2; cases h2
  rw [cc6CountP, cc6CountN, ← Finset.card_union_of_disjoint hdisj, hpart, Finset.card_univ, Fintype.card_fin]

theorem cc6WordVertex_card {k : Nat} (W : Fin k → CC6Letter) :
    Fintype.card (CC6WordVertex W) = 118 * cc6CountP W + 58 * cc6CountN W := by
  rw [Fintype.card_sigma]
  have hsum : ∑ i : Fin k, Fintype.card (Fin (cc6PoleSize (W i))) =
      ∑ i : Fin k, if W i = .P then 118 else 58 := by
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Fintype.card_eq_nat_card, Nat.card_fin]
    cases hWi : W i <;> simp [cc6PoleSize]
  rw [hsum]
  have hsplit : ∑ i : Fin k, (if W i = .P then 118 else 58) =
      (∑ _i ∈ univ.filter (fun i : Fin k => W i = .P), 118) +
      (∑ _i ∈ univ.filter (fun i : Fin k => W i = .N), 58) := by
    rw [← Finset.sum_filter_add_sum_filter_not (s := univ) (p := fun i : Fin k => W i = .P)]
    congr 1
    · refine Finset.sum_congr rfl fun i hi => ?_
      simp only [mem_filter, mem_univ, true_and] at hi
      simp [hi]
    · have hfilt : univ.filter (fun i : Fin k => ¬ W i = .P) =
          univ.filter (fun i : Fin k => W i = .N) := by
        ext i; cases h : W i <;> simp [h]
      rw [hfilt]
      refine Finset.sum_congr rfl fun i hi => ?_
      simp only [mem_filter, mem_univ, true_and] at hi
      simp [hi]
  rw [hsplit, Finset.sum_const, Finset.sum_const, smul_eq_mul, smul_eq_mul]
  rw [cc6CountP, cc6CountN]
  ring

theorem cc6WordGraph_cubic {k : Nat} [NeZero k] (W : Fin k → CC6Letter) :
    (cc6WordGraph W).IsCubic := by
  intro ⟨i, u⟩
  let G := cc6WordGraph W
  let G0 := cc6PoleGraph (W i)
  have hdeg0 : G0.degree u = if ∃ j : Fin 6, cc6TerminalVert (W i) j = u then 2 else 3 :=
    cc6PoleGraph_degree_iff (W i) u
  let intN : Finset (CC6WordVertex W) :=
    (G0.neighborFinset u).map ⟨fun v => ⟨i, v⟩, fun v1 v2 h => eq_of_heq (Sigma.ext_iff.mp h).2⟩
  have hint_mem (y : CC6WordVertex W) : y ∈ intN ↔ cc6InternalRel W ⟨i, u⟩ y := by
    simp only [intN, Finset.mem_map, SimpleGraph.mem_neighborFinset]
    constructor
    · rintro ⟨v, hv, rfl⟩; exact ⟨rfl, hv⟩
    · rintro ⟨h1, hadj⟩
      rcases y with ⟨y1, y2⟩; dsimp only at h1 hadj; subst h1
      exact ⟨y2, hadj, rfl⟩
  have hint_card : intN.card = G0.degree u := by
    rw [Finset.card_map, SimpleGraph.card_neighborFinset_eq_degree]
  let extN : Finset (CC6WordVertex W) :=
    if u = cc6Left (W i) 0 then {⟨i - 1, cc6Right (W (i - 1)) 0⟩}
    else if u = cc6Left (W i) 1 then {⟨i - 1, cc6Right (W (i - 1)) 1⟩}
    else if u = cc6Left (W i) 2 then {⟨i - 1, cc6Right (W (i - 1)) 2⟩}
    else if u = cc6Right (W i) 0 then {⟨i + 1, cc6Left (W (i + 1)) 0⟩}
    else if u = cc6Right (W i) 1 then {⟨i + 1, cc6Left (W (i + 1)) 1⟩}
    else if u = cc6Right (W i) 2 then {⟨i + 1, cc6Left (W (i + 1)) 2⟩}
    else ∅
  have hinj := cc6TerminalVert_injective (W i)
  have hne_idx : ∀ a b : Fin 6, a ≠ b →
      cc6TerminalVert (W i) a ≠ cc6TerminalVert (W i) b := fun a b hab he => hab (hinj he)
  have h01 : cc6Left (W i) 0 ≠ cc6Left (W i) 1 := hne_idx 0 1 (by decide)
  have h02 : cc6Left (W i) 0 ≠ cc6Left (W i) 2 := hne_idx 0 2 (by decide)
  have h03 : cc6Left (W i) 0 ≠ cc6Right (W i) 0 := hne_idx 0 3 (by decide)
  have h04 : cc6Left (W i) 0 ≠ cc6Right (W i) 1 := hne_idx 0 4 (by decide)
  have h05 : cc6Left (W i) 0 ≠ cc6Right (W i) 2 := hne_idx 0 5 (by decide)
  have h12 : cc6Left (W i) 1 ≠ cc6Left (W i) 2 := hne_idx 1 2 (by decide)
  have h13 : cc6Left (W i) 1 ≠ cc6Right (W i) 0 := hne_idx 1 3 (by decide)
  have h14 : cc6Left (W i) 1 ≠ cc6Right (W i) 1 := hne_idx 1 4 (by decide)
  have h15 : cc6Left (W i) 1 ≠ cc6Right (W i) 2 := hne_idx 1 5 (by decide)
  have h23 : cc6Left (W i) 2 ≠ cc6Right (W i) 0 := hne_idx 2 3 (by decide)
  have h24 : cc6Left (W i) 2 ≠ cc6Right (W i) 1 := hne_idx 2 4 (by decide)
  have h25 : cc6Left (W i) 2 ≠ cc6Right (W i) 2 := hne_idx 2 5 (by decide)
  have h34 : cc6Right (W i) 0 ≠ cc6Right (W i) 1 := hne_idx 3 4 (by decide)
  have h35 : cc6Right (W i) 0 ≠ cc6Right (W i) 2 := hne_idx 3 5 (by decide)
  have h45 : cc6Right (W i) 1 ≠ cc6Right (W i) 2 := hne_idx 4 5 (by decide)
  have hsigma : ∀ {k0 : Fin k} {v : Fin (cc6PoleSize (W k0))},
      (⟨i, u⟩ : CC6WordVertex W) = ⟨k0, v⟩ → ∃ hk : i = k0, u = hk ▸ v := by
    intro k0 v h; cases h; exact ⟨rfl, rfl⟩
  have hjunc_iff (y : CC6WordVertex W) :
      cc6JunctionRel W ⟨i, u⟩ y ↔
        (∃ l : Fin 3, u = cc6Right (W i) l ∧ y = ⟨i + 1, cc6Left (W (i + 1)) l⟩) ∨
        (∃ l : Fin 3, u = cc6Left (W i) l ∧ y = ⟨i - 1, cc6Right (W (i - 1)) l⟩) := by
    constructor
    · rintro ⟨k0, l, ⟨hx, hy⟩ | ⟨hy, hx⟩⟩
      · left; obtain ⟨rfl, hu⟩ := hsigma hx; exact ⟨l, hu, hy⟩
      · right
        have hki : k0 = i - 1 := eq_sub_of_add_eq (congrArg Sigma.fst hx).symm
        subst hki
        rw [sub_add_cancel] at hx
        obtain ⟨_, hu⟩ := hsigma hx
        exact ⟨l, hu, hy⟩
    · rintro (⟨l, rfl, rfl⟩ | ⟨l, rfl, rfl⟩)
      · exact ⟨i, l, Or.inl ⟨rfl, rfl⟩⟩
      · refine ⟨i - 1, l, Or.inr ⟨rfl, ?_⟩⟩
        rw [sub_add_cancel]
  have hext_mem (y : CC6WordVertex W) : y ∈ extN ↔ cc6JunctionRel W ⟨i, u⟩ y := by
    rw [hjunc_iff]
    by_cases ha : u = cc6Left (W i) 0
    · simp only [extN, ha, ↓reduceIte, Finset.mem_singleton]
      constructor
      · rintro rfl; right; exact ⟨0, rfl, rfl⟩
      · rintro (⟨l, hu, _⟩ | ⟨l, hu, hy⟩)
        · fin_cases l <;> [exact absurd hu h03; exact absurd hu h04; exact absurd hu h05]
        · fin_cases l
          · exact hy
          · exact absurd hu h01
          · exact absurd hu h02
    · by_cases hb : u = cc6Left (W i) 1
      · simp only [extN, hb, h01.symm, ↓reduceIte, Finset.mem_singleton]
        constructor
        · rintro rfl; right; exact ⟨1, rfl, rfl⟩
        · rintro (⟨l, hu, _⟩ | ⟨l, hu, hy⟩)
          · fin_cases l <;> [exact absurd hu h13; exact absurd hu h14; exact absurd hu h15]
          · fin_cases l
            · exact absurd hu h01.symm
            · exact hy
            · exact absurd hu h12
      · by_cases hc : u = cc6Left (W i) 2
        · simp only [extN, hc, h02.symm, h12.symm, ↓reduceIte, Finset.mem_singleton]
          constructor
          · rintro rfl; right; exact ⟨2, rfl, rfl⟩
          · rintro (⟨l, hu, _⟩ | ⟨l, hu, hy⟩)
            · fin_cases l <;> [exact absurd hu h23; exact absurd hu h24; exact absurd hu h25]
            · fin_cases l
              · exact absurd hu h02.symm
              · exact absurd hu h12.symm
              · exact hy
        · by_cases hd : u = cc6Right (W i) 0
          · simp only [extN, hd, h03.symm, h13.symm, h23.symm, ↓reduceIte, Finset.mem_singleton]
            constructor
            · rintro rfl; left; exact ⟨0, rfl, rfl⟩
            · rintro (⟨l, hu, hy⟩ | ⟨l, hu, _⟩)
              · fin_cases l
                · exact hy
                · exact absurd hu h34
                · exact absurd hu h35
              · fin_cases l <;> [exact absurd hu h03.symm; exact absurd hu h13.symm; exact absurd hu h23.symm]
          · by_cases he : u = cc6Right (W i) 1
            · simp only [extN, he, h04.symm, h14.symm, h24.symm, h34.symm,
                ↓reduceIte, Finset.mem_singleton]
              constructor
              · rintro rfl; left; exact ⟨1, rfl, rfl⟩
              · rintro (⟨l, hu, hy⟩ | ⟨l, hu, _⟩)
                · fin_cases l
                  · exact absurd hu h34.symm
                  · exact hy
                  · exact absurd hu h45
                · fin_cases l <;> [exact absurd hu h04.symm; exact absurd hu h14.symm; exact absurd hu h24.symm]
            · by_cases hf : u = cc6Right (W i) 2
              · simp only [extN, hf, h05.symm, h15.symm, h25.symm,
                  h35.symm, h45.symm, ↓reduceIte, Finset.mem_singleton]
                constructor
                · rintro rfl; left; exact ⟨2, rfl, rfl⟩
                · rintro (⟨l, hu, hy⟩ | ⟨l, hu, _⟩)
                  · fin_cases l
                    · exact absurd hu h35.symm
                    · exact absurd hu h45.symm
                    · exact hy
                  · fin_cases l <;> [exact absurd hu h05.symm; exact absurd hu h15.symm; exact absurd hu h25.symm]
              · simp only [extN, ha, hb, hc, hd, he, hf, ↓reduceIte, Finset.notMem_empty,
                  false_iff, not_or]
                constructor
                · rintro ⟨l, hu, _⟩; fin_cases l <;> [exact hd hu; exact he hu; exact hf hu]
                · rintro ⟨l, hu, _⟩; fin_cases l <;> [exact ha hu; exact hb hu; exact hc hu]
  have hdisj : Disjoint intN extN := by
    rw [Finset.disjoint_left]
    intro y hy1 hy2
    rw [hint_mem] at hy1
    rw [hext_mem] at hy2
    obtain ⟨hyi, hint⟩ := hy1
    rcases y with ⟨y1, y2⟩
    dsimp only at hyi hint
    subst hyi
    rw [hjunc_iff] at hy2
    rcases hy2 with ⟨l, hu, hy⟩ | ⟨l, hu, hy⟩
    · have hisuc : i = i + 1 := congrArg (fun z : CC6WordVertex W => z.1) hy
      have hy2 := cc6_snd_eq hisuc hy
      rw [hu, hy2] at hint
      exact cc6_adj_rl_false W hisuc l l hint
    · have hipred : i = i - 1 := congrArg (fun z : CC6WordVertex W => z.1) hy
      have hy2 := cc6_snd_eq hipred hy
      rw [hu, hy2] at hint
      exact cc6_adj_lr_false W hipred l l hint
  have hunion : G.neighborFinset ⟨i, u⟩ = intN ∪ extN := by
    ext y
    rw [SimpleGraph.mem_neighborFinset, cc6WordGraph_adj_iff, Finset.mem_union, hint_mem, hext_mem]
  have hterm_ext : (∃ j : Fin 6, cc6TerminalVert (W i) j = u) → extN.card = 1 := by
    intro hex
    have hcases : u = cc6Left (W i) 0 ∨ u = cc6Left (W i) 1 ∨ u = cc6Left (W i) 2 ∨
        u = cc6Right (W i) 0 ∨ u = cc6Right (W i) 1 ∨ u = cc6Right (W i) 2 := by
      obtain ⟨j, rfl⟩ := hex
      fin_cases j <;> simp [cc6TerminalVert]
    rcases hcases with ha | hb | hc | hd | he | hf
    · simp [extN, ha]
    · simp [extN, hb, h01.symm]
    · simp [extN, hc, h02.symm, h12.symm]
    · simp [extN, hd, h03.symm, h13.symm, h23.symm]
    · simp [extN, he, h04.symm, h14.symm, h24.symm, h34.symm]
    · simp [extN, hf, h05.symm, h15.symm, h25.symm, h35.symm, h45.symm]
  have hnonterm_ext : ¬ (∃ j : Fin 6, cc6TerminalVert (W i) j = u) → extN.card = 0 := by
    intro hne
    have ha : u ≠ cc6Left (W i) 0 := fun h => hne ⟨0, h.symm⟩
    have hb : u ≠ cc6Left (W i) 1 := fun h => hne ⟨1, h.symm⟩
    have hc : u ≠ cc6Left (W i) 2 := fun h => hne ⟨2, h.symm⟩
    have hd : u ≠ cc6Right (W i) 0 := fun h => hne ⟨3, h.symm⟩
    have he : u ≠ cc6Right (W i) 1 := fun h => hne ⟨4, h.symm⟩
    have hf : u ≠ cc6Right (W i) 2 := fun h => hne ⟨5, h.symm⟩
    simp [extN, ha, hb, hc, hd, he, hf]
  rw [← SimpleGraph.card_neighborFinset_eq_degree,
    hunion, Finset.card_union_of_disjoint hdisj, hint_card, hdeg0]
  by_cases hex : ∃ j : Fin 6, cc6TerminalVert (W i) j = u
  · simp [hex, hterm_ext hex]
  · simp [hex, hnonterm_ext hex]

/-- Circular `SmallCutComposition` (`m = 3`) for `cc6WordGraph W`. -/
def cc6SmallCutComposition {k : Nat} [NeZero k] (W : Fin k → CC6Letter) :
    SnarkBounds.SmallCutComposition (cc6WordGraph W) (k - 1) 3 where
  blockOf x := Fin.cast (by have := NeZero.pos k; omega) x.1
  left i j :=
    let i0 : Fin k := Fin.cast (by have := NeZero.pos k; omega) i
    ⟨i0, cc6Left (W i0) j⟩
  right i j :=
    let i0 : Fin k := Fin.cast (by have := NeZero.pos k; omega) i
    ⟨i0, cc6Right (W i0) j⟩
  left_block _ _ := by simp
  right_block _ _ := by simp
  junction_adj i j := by
    let i0 : Fin k := Fin.cast (by have := NeZero.pos k; omega) i
    have hsucc : Fin.cast (by have := NeZero.pos k; omega) (i + 1) = i0 + 1 := by
      ext; simp [i0, Fin.val_add]; congr 1; exact Nat.sub_add_cancel (NeZero.pos k)
    rw [cc6WordGraph_adj_iff]
    right
    refine ⟨i0, j, Or.inl ⟨rfl, ?_⟩⟩
    dsimp only
    rw [hsucc]
  junction_injective := by
    rintro ⟨i1, j1⟩ ⟨i2, j2⟩ h
    dsimp only at h
    rcases Sym2.eq_iff.mp h with ⟨h1, _⟩ | ⟨h1, _⟩
    · let a1 : Fin k := Fin.cast (by have := NeZero.pos k; omega) i1
      let a2 : Fin k := Fin.cast (by have := NeZero.pos k; omega) i2
      have hi : a1 = a2 := congrArg Sigma.fst h1
      have hi' : i1 = i2 := Fin.cast_injective _ hi
      subst hi'
      have hv := eq_of_heq (Sigma.ext_iff.mp h1).2
      have hj : (⟨3 + j1.val, by omega⟩ : Fin 6) = ⟨3 + j2.val, by omega⟩ :=
        cc6TerminalVert_injective (W a1) (by fin_cases j1 <;> fin_cases j2 <;> exact hv)
      have hjv := congrArg Fin.val hj
      simp only [Nat.add_left_cancel_iff] at hjv
      exact Prod.ext rfl (Fin.ext hjv)
    · exfalso
      let a1 : Fin k := Fin.cast (by have := NeZero.pos k; omega) i1
      let a2 : Fin k := Fin.cast (by have := NeZero.pos k; omega) (i2 + 1)
      have hi : a1 = a2 := congrArg Sigma.fst h1
      have hv := cc6_snd_eq hi h1
      exact cc6_right_eq_left_false W hi j1 j2 hv
  link_same_block := by
    intro u v hadj hnotj
    rw [cc6WordGraph_adj_iff] at hadj
    rcases hadj with ⟨hblk, _⟩ | ⟨i, lane, ⟨hu, hv⟩ | ⟨hv, hu⟩⟩
    · exact congrArg (Fin.cast _) hblk
    · exfalso
      let ic : Fin ((k - 1) + 1) := Fin.cast (by have := NeZero.pos k; omega) i
      have hic : Fin.cast (by have := NeZero.pos k; omega) ic = i := rfl
      have hsucc : Fin.cast (by have := NeZero.pos k; omega) (ic + 1) = i + 1 := by
        ext; simp [ic, Fin.val_add]; congr 1; exact Nat.sub_add_cancel (NeZero.pos k)
      apply hnotj ic lane
      rw [hu, hv]; dsimp only; rw [hic, hsucc]
    · exfalso
      let ic : Fin ((k - 1) + 1) := Fin.cast (by have := NeZero.pos k; omega) i
      have hic : Fin.cast (by have := NeZero.pos k; omega) ic = i := rfl
      have hsucc : Fin.cast (by have := NeZero.pos k; omega) (ic + 1) = i + 1 := by
        ext; simp [ic, Fin.val_add]; congr 1; exact Nat.sub_add_cancel (NeZero.pos k)
      apply hnotj ic lane
      rw [hu, hv, Sym2.eq_swap]; dsimp only; rw [hic, hsucc]

end SnarkBounds.DefectRatio
