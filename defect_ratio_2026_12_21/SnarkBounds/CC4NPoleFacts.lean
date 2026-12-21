module

public import Cubic.Basic
public import Cubic.GraphData
public import SnarkBounds.BoundaryMembership
public import SnarkBounds.FourPoleClosure
public import SnarkBounds.GraphIsoCoverage
public import SnarkBounds.GraphProperties
public import SnarkBounds.IntervalDilution
public import SnarkBounds.MatchingCertificate
public import SnarkBounds.CC4NPole.Tables
public import SnarkBounds.CC4NPole.Blocks0
public import SnarkBounds.CC4NPole.Blocks1
public import SnarkBounds.CC4NPole.Blocks2
public import SnarkBounds.CC4NPole.Blocks3

@[expose] public section


/-!
# Pole N of cyclic connectivity four

Basic facts about the pole `cc4NPole`: its edge list, cubicity, connectivity,
girth, and the bridge-cycle and cut classifications used by the
cyclic-connectivity-four admissibility route.
-/

namespace SnarkBounds

open SimpleGraph Finset

/-- Internal edges of `N`, the Petersen graph minus adjacent vertices 0 and
1, relabelled increasingly from `{2,...,9}` to `Fin 8`. Under this relabelling
the connector order `(4,5;2,6)` becomes `(2,3;0,4)`. -/
def cc4NEdges : Finset (Sym2 (Fin 8)) :=
  ([s(0,1), s(0,5), s(1,2), s(1,6), s(2,7), s(3,5), s(3,6),
    s(4,6), s(4,7), s(5,7)] : List (Sym2 (Fin 8))).toFinset

abbrev cc4NPole : FourPole where
  Vertex := Fin 8
  vertexFintype := inferInstance
  vertexDecidableEq := inferInstance
  graph := Cubic.GraphData.graphOfEdgeFinset cc4NEdges
  graphDecidableAdj := Cubic.GraphData.graphOfEdgeFinsetDecidableAdj cc4NEdges
  left | 0 => 2 | 1 => 3
  right | 0 => 0 | 1 => 4

lemma cc4NEdges_loopless : ∀ x : Fin 8, s(x, x) ∉ cc4NEdges := by
  decide +kernel

lemma cc4NPole_edgeFinset_eq : cc4NPole.graph.edgeFinset = cc4NEdges :=
  Cubic.GraphData.graphOfEdgeFinset_edgeFinset cc4NEdges cc4NEdges_loopless

lemma cc4NPole_wellFormed : cc4NPole.IsWellFormed := by
  have hd := cc4NPole_edgeFinset_eq
  dsimp [FourPole.IsWellFormed, FourPole.terminals, SimpleGraph.incident]
  rw [hd]
  decide +kernel

lemma cc4NPole_cubic : cc4NPole.IsCubicCompletion := by
  have hd := cc4NPole_edgeFinset_eq
  dsimp [FourPole.IsCubicCompletion, FourPole.terminals, SimpleGraph.incident]
  rw [hd]
  change ∀ z : Fin 8, if z ∈ ((Finset.univ.image (fun i : Fin 2 => cc4NPole.left i)) ∪
      (Finset.univ.image (fun i : Fin 2 => cc4NPole.right i))) then
        (cc4NEdges.filter (fun e => z ∈ e)).card = 2
      else (cc4NEdges.filter (fun e => z ∈ e)).card = 3
  decide +kernel

def nParent : Fin 8 → Fin 8
  | 0 => 0
  | 1 => 0
  | 2 => 1
  | 3 => 5
  | 4 => 6
  | 5 => 0
  | 6 => 1
  | 7 => 2

lemma nParent_step (v : Fin 8) : v = nParent v ∨ cc4NPole.graph.Adj v (nParent v) := by
  have hd := cc4NPole_edgeFinset_eq
  revert v
  decide +kernel

lemma nParent_reachable (v : Fin 8) : cc4NPole.graph.Reachable v (nParent v) := by
  rcases nParent_step v with hv | hadj
  · exact hv ▸ SimpleGraph.Reachable.refl v
  · exact hadj.reachable

lemma nParent_iterate_reachable (k : Nat) (v : Fin 8) :
    cc4NPole.graph.Reachable v (nParent^[k] v) := by
  induction k generalizing v with
  | zero => exact SimpleGraph.Reachable.refl v
  | succ k ih =>
      rw [Function.iterate_succ_apply]
      exact (nParent_reachable v).trans (ih (nParent v))

theorem cc4NPole_connected : cc4NPole.graph.Connected := by
  have hreach (v : Fin 8) : cc4NPole.graph.Reachable v (0 : Fin 8) := by
    have h4 : nParent^[4] v = 0 := by
      revert v
      decide +kernel
    have h_rec := nParent_iterate_reachable 4 v
    rw [h4] at h_rec
    exact h_rec
  exact { preconnected := fun u v => (hreach u).trans (hreach v).symm, nonempty := ⟨(0 : Fin 8)⟩ }

lemma cc4NPole_adj_iff (a b : Fin 8) :
    cc4NPole.graph.Adj a b ↔ s(a, b) ∈ cc4NEdges ∧ a ≠ b := by
  dsimp [cc4NPole, Cubic.GraphData.graphOfEdgeFinset]
  rw [fromRel_adj, Sym2.eq_swap]
  tauto

def cc4NCycleA : cc4NPole.graph.Walk (0 : Fin 8) (0 : Fin 8) :=
  Walk.cons (u := (0 : Fin 8)) (v := 1) (by rw [cc4NPole_adj_iff]; decide +kernel)
  (Walk.cons (u := (1 : Fin 8)) (v := 6) (by rw [cc4NPole_adj_iff]; decide +kernel)
  (Walk.cons (u := (6 : Fin 8)) (v := 3) (by rw [cc4NPole_adj_iff]; decide +kernel)
  (Walk.cons (u := (3 : Fin 8)) (v := 5) (by rw [cc4NPole_adj_iff]; decide +kernel)
  (Walk.cons (u := (5 : Fin 8)) (v := 0) (by rw [cc4NPole_adj_iff]; decide +kernel)
    Walk.nil))))

def cc4NCycleB : cc4NPole.graph.Walk (0 : Fin 8) (0 : Fin 8) :=
  Walk.cons (u := (0 : Fin 8)) (v := 1) (by rw [cc4NPole_adj_iff]; decide +kernel)
  (Walk.cons (u := (1 : Fin 8)) (v := 2) (by rw [cc4NPole_adj_iff]; decide +kernel)
  (Walk.cons (u := (2 : Fin 8)) (v := 7) (by rw [cc4NPole_adj_iff]; decide +kernel)
  (Walk.cons (u := (7 : Fin 8)) (v := 5) (by rw [cc4NPole_adj_iff]; decide +kernel)
  (Walk.cons (u := (5 : Fin 8)) (v := 0) (by rw [cc4NPole_adj_iff]; decide +kernel)
    Walk.nil))))

def cc4NCycleC : cc4NPole.graph.Walk (3 : Fin 8) (3 : Fin 8) :=
  Walk.cons (u := (3 : Fin 8)) (v := 6) (by rw [cc4NPole_adj_iff]; decide +kernel)
  (Walk.cons (u := (6 : Fin 8)) (v := 4) (by rw [cc4NPole_adj_iff]; decide +kernel)
  (Walk.cons (u := (4 : Fin 8)) (v := 7) (by rw [cc4NPole_adj_iff]; decide +kernel)
  (Walk.cons (u := (7 : Fin 8)) (v := 5) (by rw [cc4NPole_adj_iff]; decide +kernel)
  (Walk.cons (u := (5 : Fin 8)) (v := 3) (by rw [cc4NPole_adj_iff]; decide +kernel)
    Walk.nil))))

lemma cc4NCycleA_isCycle : cc4NCycleA.IsCycle := by
  refine ⟨⟨⟨by decide⟩, fun h => by contradiction⟩, by decide⟩

lemma cc4NCycleB_isCycle : cc4NCycleB.IsCycle := by
  refine ⟨⟨⟨by decide⟩, fun h => by contradiction⟩, by decide⟩

lemma cc4NCycleC_isCycle : cc4NCycleC.IsCycle := by
  refine ⟨⟨⟨by decide⟩, fun h => by contradiction⟩, by decide⟩

lemma cc4NPole_edge_in_cycles (e : Sym2 (Fin 8))
    (he : e ∈ cc4NPole.graph.edgeFinset) :
    e ∈ cc4NCycleA.edges ∨
      e ∈ cc4NCycleB.edges ∨ e ∈ cc4NCycleC.edges := by
  rw [cc4NPole_edgeFinset_eq] at he
  revert e he
  decide +kernel

lemma cc4NPole_hasNoBridge : SimpleGraph.HasNoBridge cc4NPole.graph := by
  intro e he hbridge
  rw [SimpleGraph.isBridge_iff_forall_cycle_notMem (SimpleGraph.mem_edgeFinset.mp he)] at hbridge
  rcases cc4NPole_edge_in_cycles e he with h | h | h
  · exact hbridge cc4NCycleA cc4NCycleA_isCycle h
  · exact hbridge cc4NCycleB cc4NCycleB_isCycle h
  · exact hbridge cc4NCycleC cc4NCycleC_isCycle h

lemma cc4NPole_adj_table (i j : Fin 8) :
    cc4NPole.graph.Adj i j ↔ cc4NAdjTbl i j = true := by
  rw [cc4NPole_adj_iff]
  revert i j
  decide +kernel

lemma cc4NPole_terminals_eq : cc4NPole.terminals = cc4NTerminals := by
  decide +kernel

/-- The two-cut classification of `N` on all masks `m < 2 ^ 8`. -/
theorem cc4N_twoCut_mask : ∀ m, m < 2 ^ 8 →
    (MaskReflection.cutPairs cc4NAdjTbl (MaskReflection.maskFinset 8 m)).card = 2 →
      ((∃ z ∈ cc4NTerminals, MaskReflection.maskFinset 8 m = {z} ∨
          Finset.univ \ MaskReflection.maskFinset 8 m = {z}) ∨
        (MaskReflection.maskFinset 8 m ∩ cc4NTerminals).card = 2) :=
  mask_of_blocks (n := 8) (by norm_num) fun k hk => by
    interval_cases k
    exacts [cc4NPole_twoCut_block00, cc4NPole_twoCut_block01, cc4NPole_twoCut_block02,
      cc4NPole_twoCut_block03, cc4NPole_twoCut_block04, cc4NPole_twoCut_block05,
      cc4NPole_twoCut_block06, cc4NPole_twoCut_block07]

/-- The three-cut classification of `N` on all masks `m < 2 ^ 8`. -/
theorem cc4N_threeCut_mask : ∀ m, m < 2 ^ 8 →
    (MaskReflection.cutPairs cc4NAdjTbl (MaskReflection.maskFinset 8 m)).card = 3 →
    (cc4NTerminals ⊆ MaskReflection.maskFinset 8 m ∨
        cc4NTerminals ⊆ Finset.univ \ MaskReflection.maskFinset 8 m) →
      ((cc4NTerminals ⊆ MaskReflection.maskFinset 8 m ∧
          ∃ z, z ∉ cc4NTerminals ∧ Finset.univ \ MaskReflection.maskFinset 8 m = {z}) ∨
        (cc4NTerminals ⊆ Finset.univ \ MaskReflection.maskFinset 8 m ∧
          ∃ z, z ∉ cc4NTerminals ∧ MaskReflection.maskFinset 8 m = {z})) :=
  mask_of_blocks (n := 8) (by norm_num) fun k hk => by
    interval_cases k
    exacts [cc4NPole_threeCut_block00, cc4NPole_threeCut_block01, cc4NPole_threeCut_block02,
      cc4NPole_threeCut_block03, cc4NPole_threeCut_block04, cc4NPole_threeCut_block05,
      cc4NPole_threeCut_block06, cc4NPole_threeCut_block07]

lemma cc4NPole_twoCut_classification (X : Finset cc4NPole.Vertex)
    (h : (SimpleGraph.edgeBoundary cc4NPole.graph X).card = 2) :
    cc4NPole.CutIsolatesTerminal X ∨ cc4NPole.CutSplitsTerminalsTwoTwo X := by
  rw [MaskReflection.card_boundary_eq_pairs cc4NPole.graph cc4NAdjTbl cc4NPole_adj_table X] at h
  obtain ⟨m, hm, rfl⟩ := MaskReflection.exists_maskFinset_eq X
  have key := cc4N_twoCut_mask m hm h
  unfold FourPole.CutIsolatesTerminal FourPole.CutSplitsTerminalsTwoTwo
  rw [cc4NPole_terminals_eq]
  exact key

lemma cc4NPole_threeCut_classification (X : Finset cc4NPole.Vertex)
    (h : (SimpleGraph.edgeBoundary cc4NPole.graph X).card = 3)
    (hterm : cc4NPole.terminals ⊆ X ∨ cc4NPole.terminals ⊆ Finset.univ \ X) :
    cc4NPole.CutIsolatesNonterminalOppositeAllTerminals X := by
  rw [MaskReflection.card_boundary_eq_pairs cc4NPole.graph cc4NAdjTbl cc4NPole_adj_table X] at h
  rw [cc4NPole_terminals_eq] at hterm
  obtain ⟨m, hm, rfl⟩ := MaskReflection.exists_maskFinset_eq X
  have key := cc4N_threeCut_mask m hm h hterm
  unfold FourPole.CutIsolatesNonterminalOppositeAllTerminals
  rw [cc4NPole_terminals_eq]
  exact key

lemma cc4NPole_no_triangle (a b c : Fin 8) :
    ¬ (cc4NPole.graph.Adj a b ∧ cc4NPole.graph.Adj b c ∧ cc4NPole.graph.Adj c a) := by
  revert a b c
  decide +kernel

lemma cc4NPole_no_four_cycle (a b c d : Fin 8) (hac : a ≠ c) (hbd : b ≠ d) :
    ¬ (cc4NPole.graph.Adj a b ∧ cc4NPole.graph.Adj b c ∧ cc4NPole.graph.Adj c d ∧ cc4NPole.graph.Adj d a) := by
  revert a b c d hac hbd
  decide +kernel

def cc4NCycle5 : cc4NPole.graph.Walk (0 : Fin 8) (0 : Fin 8) :=
  cc4NCycleA

lemma cc4NCycle5_isCycle : cc4NCycle5.IsCycle :=
  cc4NCycleA_isCycle

lemma cc4NPole_no_cycle_three (a : Fin 8) (w : cc4NPole.graph.Walk a a) (hw : w.IsCycle) (h3 : w.length = 3) :
    False := by
  cases w with
  | nil =>
    dsimp [Walk.length] at h3
    omega
  | cons h1 p' =>
    cases p' with
    | nil =>
      dsimp [Walk.length] at h3
      omega
    | cons h2 p'' =>
      cases p'' with
      | nil =>
        dsimp [Walk.length] at h3
        omega
      | cons h3' p''' =>
        cases p''' with
        | nil =>
          exact cc4NPole_no_triangle _ _ _ ⟨h1, h2, h3'⟩
        | cons h4 p'''' =>
          dsimp [Walk.length] at h3
          omega

lemma cc4NPole_no_cycle_four (a : Fin 8) (w : cc4NPole.graph.Walk a a) (hw : w.IsCycle) (h4 : w.length = 4) :
    False := by
  cases w with
  | nil =>
    dsimp [Walk.length] at h4
    omega
  | cons h1 p' =>
    cases p' with
    | nil =>
      dsimp [Walk.length] at h4
      omega
    | cons h2 p'' =>
      cases p'' with
      | nil =>
        dsimp [Walk.length] at h4
        omega
      | cons h3 p''' =>
        cases p''' with
        | nil =>
          dsimp [Walk.length] at h4
          omega
        | cons h4' p'''' =>
          cases p'''' with
          | nil =>
            have hnodup := hw.support_nodup
            dsimp [Walk.support] at hnodup
            simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false] at hnodup
            refine cc4NPole_no_four_cycle _ _ _ _ ?_ ?_ ⟨h1, h2, h3, h4'⟩
            · intro heq
              subst heq
              exact hnodup.2.1 (Or.inr rfl)
            · intro heq
              subst heq
              exact hnodup.1 (Or.inr (Or.inl rfl))
          | cons h5 p''''' =>
            dsimp [Walk.length] at h4
            omega

theorem cc4NPole_girth : 5 ≤ cc4NPole.graph.girth := by
  have hegirth_le : cc4NPole.graph.egirth ≤ (5 : ℕ∞) := by
    have hle : cc4NPole.graph.egirth ≤ (cc4NCycle5.length : ℕ∞) :=
      iInf_le_of_le (0 : Fin 8)
        (iInf_le_of_le cc4NCycle5 (iInf_le_of_le cc4NCycle5_isCycle (le_refl _)))
    exact hle
  have hegirth_ge : (5 : ℕ∞) ≤ cc4NPole.graph.egirth := by
    rw [SimpleGraph.le_egirth]
    intro a w hw
    have h3le := hw.three_le_length
    have hne3 : w.length ≠ 3 := fun h3 => cc4NPole_no_cycle_three a w hw h3
    have hne4 : w.length ≠ 4 := fun h4 => cc4NPole_no_cycle_four a w hw h4
    have : 5 ≤ w.length := by omega
    exact_mod_cast this
  have hegirth_eq : cc4NPole.graph.egirth = 5 := le_antisymm hegirth_le hegirth_ge
  dsimp [SimpleGraph.girth]
  rw [hegirth_eq]
  decide

/-- Structural certificate for the eight-vertex neutral pole. -/
theorem cc4NPole_cutAdmissible : CutAdmissibleFourPole cc4NPole := by
  exact ⟨cc4NPole_wellFormed, cc4NPole_cubic, cc4NPole_connected,
    cc4NPole_girth, cc4NPole_hasNoBridge,
    cc4NPole_twoCut_classification, cc4NPole_threeCut_classification⟩

end SnarkBounds
