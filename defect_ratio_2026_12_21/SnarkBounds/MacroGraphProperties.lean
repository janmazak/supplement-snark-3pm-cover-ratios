module

public import SnarkBounds.ColumnWordGraph
public import SnarkBounds.PetersenExpansion
public import Cubic.Basic

@[expose] public section


namespace SnarkBounds

theorem macroWordGraph_cubic (a c r : Nat) (hN : 0 < macroColumnCount a c r)
    (h4 : 4 ≤ macroColumnCount a c r) :
    IsCubic (macroWordGraph a c r hN) := by
  let : NeZero (macroColumnCount a c r) := ⟨Nat.ne_of_gt hN⟩
  simpa [macroWordGraph] using
    circularWordGraph_cubic (macroWord a c r) (by omega)

/-! The H5 expansion interface.  A non-R macro column replaces the ladder
vertex in the row selected by its T/B orientation; the other ladder vertex is
retained as an ordinary vertex. -/

noncomputable def macroExpansionBaseSet (a c r : Nat) :
    Finset (Fin (macroColumnCount a c r) × Fin 2) :=
  Finset.univ.filter (fun v =>
    (macroWord a c r v.1 = .T ∧ v.2 = 0) ∨
    (macroWord a c r v.1 = .B ∧ v.2 = 1))

lemma macroExpansionBaseSet_mem_iff (a c r : Nat)
    (v : Fin (macroColumnCount a c r) × Fin 2) :
    v ∈ macroExpansionBaseSet a c r ↔
      (macroWord a c r v.1 = .T ∧ v.2 = 0) ∨
      (macroWord a c r v.1 = .B ∧ v.2 = 1) := by
  simp [macroExpansionBaseSet]

lemma macroExpansionBaseSet_zero_mem (a c r : Nat) (ha : 0 < a) (hr : 0 < r)
    (hN : 0 < macroColumnCount a c r) :
    ((⟨0, by omega⟩ : Fin (macroColumnCount a c r)), (0 : Fin 2)) ∈
      macroExpansionBaseSet a c r := by
  rw [macroExpansionBaseSet_mem_iff]
  left
  constructor
  · simp only [macroWord]
    have hmul : 0 < r * a := Nat.mul_pos hr ha
    have hthr : 0 < 2 * r * a := by nlinarith
    simp [hthr]
  · rfl

lemma macroExpansionBaseSet_nonempty (a c r : Nat) (ha : 0 < a) (hr : 0 < r)
    (hN : 0 < macroColumnCount a c r) :
    (macroExpansionBaseSet a c r).Nonempty := by
  exact ⟨((⟨0, by omega⟩ : Fin (macroColumnCount a c r)), (0 : Fin 2)),
    macroExpansionBaseSet_zero_mem a c r ha hr hN⟩

lemma nat_mod_sub_next (n i : Nat) (hn : 2 ≤ n) (hi : i < n) :
    (n - i + (i + 1) % n) % n = 1 := by
  by_cases hlast : i + 1 = n
  · rw [hlast, Nat.mod_self, Nat.add_zero]
    have : n - i = 1 := by omega
    rw [this, Nat.mod_eq_of_lt (by omega)]
  · have hlt : i + 1 < n := by omega
    rw [Nat.mod_eq_of_lt hlt]
    have : n - i + (i + 1) = n + 1 := by omega
    rw [this, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]

lemma nat_mod_sub_prev (n i : Nat) (hn : 2 ≤ n) (hi : i < n) :
    (n - (i + n - 1) % n + i) % n = 1 := by
  by_cases hzero : i = 0
  · subst hzero
    simp only [Nat.zero_add]
    have hlt : n - 1 < n := by omega
    rw [Nat.mod_eq_of_lt hlt]
    have : n - (n - 1) + 0 = 1 := by omega
    rw [this, Nat.mod_eq_of_lt (by omega)]
  · have h1 : i + n - 1 = (i - 1) + n := by omega
    rw [h1, Nat.add_mod_right]
    have hlt : i - 1 < n := by omega
    rw [Nat.mod_eq_of_lt hlt]
    have : n - (i - 1) + i = n + 1 := by omega
    rw [this, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]

lemma fin_step_edge_injective (N : Nat) [NeZero N] (hN : 3 ≤ N) :
    Function.Injective (fun i : Fin N => s(i, finNextOf N i)) := by
  intro i j heq
  rw [Sym2.eq_iff] at heq
  rcases heq with ⟨rfl, _⟩ | ⟨h1, h2⟩
  · rfl
  · have hv1 : i.val = (j.val + 1) % N := by
      have := congrArg Fin.val h1
      dsimp [finNextOf] at this
      exact this
    have hv2 : (i.val + 1) % N = j.val := by
      have := congrArg Fin.val h2
      dsimp [finNextOf] at this
      exact this
    obtain ⟨m, hm⟩ : ∃ m, N = m + 3 := ⟨N - 3, by omega⟩
    subst N
    by_cases hj : j.val + 1 = m + 3
    · rw [hj, Nat.mod_self] at hv1
      have hi0 : i.val = 0 := hv1
      rw [hi0, Nat.zero_add, Nat.mod_eq_of_lt (by omega)] at hv2
      omega
    · have hlt_j : j.val + 1 < m + 3 := by omega
      rw [Nat.mod_eq_of_lt hlt_j] at hv1
      by_cases hi : i.val + 1 = m + 3
      · rw [hi, Nat.mod_self] at hv2
        omega
      · have hlt_i : i.val + 1 < m + 3 := by omega
        rw [Nat.mod_eq_of_lt hlt_i] at hv2
        omega

lemma cycle_step_all_mem (N : Nat) [NeZero N] (Y : Finset (Fin N))
    (h_step : ∀ i ∈ Y, finNextOf N i ∈ Y) (u : Fin N) (hu : u ∈ Y) :
    ∀ k : Nat, ⟨(u.val + k) % N, Nat.mod_lt _ (NeZero.pos N)⟩ ∈ Y := by
  intro k
  induction k with
  | zero =>
      have : (u.val + 0) % N = u.val := by
        rw [add_zero, Nat.mod_eq_of_lt u.isLt]
      have heq : (⟨(u.val + 0) % N, Nat.mod_lt _ (NeZero.pos N)⟩ : Fin N) = u := by
        ext; exact this
      rw [heq]
      exact hu
  | succ k ih =>
      have h_next : finNextOf N ⟨(u.val + k) % N, Nat.mod_lt _ (NeZero.pos N)⟩ ∈ Y :=
        h_step ⟨(u.val + k) % N, Nat.mod_lt _ (NeZero.pos N)⟩ ih
      have heq : finNextOf N ⟨(u.val + k) % N, Nat.mod_lt _ (NeZero.pos N)⟩ =
                 ⟨(u.val + (k + 1)) % N, Nat.mod_lt _ (NeZero.pos N)⟩ := by
        ext
        dsimp [finNextOf]
        have h_mod : ((u.val + k) % N + 1) % N = (u.val + k + 1) % N := by
          rw [Nat.add_mod ((u.val + k) % N) 1, Nat.mod_mod, ← Nat.add_mod (u.val + k) 1]
        rw [h_mod, add_assoc]
      rwa [heq] at h_next

lemma cycle_exit_nonempty (N : Nat) [NeZero N] (Y : Finset (Fin N))
    (h1 : Y.Nonempty) (h2 : (Finset.univ \ Y).Nonempty) :
    ∃ i ∈ Y, finNextOf N i ∉ Y := by
  by_contra h_none
  push Not at h_none
  rcases h1 with ⟨u, hu⟩
  rcases h2 with ⟨w, hw⟩
  rw [Finset.mem_sdiff] at hw
  have hw_not := hw.2
  have h_all := cycle_step_all_mem N Y h_none u hu
  have hk : ∃ k, (u.val + k) % N = w.val := by
    by_cases hle : u.val ≤ w.val
    · use w.val - u.val
      have : u.val + (w.val - u.val) = w.val := by omega
      rw [this, Nat.mod_eq_of_lt w.isLt]
    · use N + w.val - u.val
      have : u.val + (N + w.val - u.val) = N + w.val := by omega
      rw [this, Nat.add_mod_left, Nat.mod_eq_of_lt w.isLt]
  rcases hk with ⟨k, hk_val⟩
  have heq : (⟨(u.val + k) % N, Nat.mod_lt _ (NeZero.pos N)⟩ : Fin N) = w := by
    ext; exact hk_val
  have hw_in := h_all k
  rw [heq] at hw_in
  exact hw_not hw_in

lemma cycle_enter_nonempty (N : Nat) [NeZero N] (Y : Finset (Fin N))
    (h1 : Y.Nonempty) (h2 : (Finset.univ \ Y).Nonempty) :
    ∃ i ∉ Y, finNextOf N i ∈ Y := by
  have h_compl_nonempty : (Finset.univ \ Y).Nonempty := h2
  have h_compl_proper : (Finset.univ \ (Finset.univ \ Y)).Nonempty := by
    have : (Finset.univ \ (Finset.univ \ Y)) = Y := Finset.sdiff_sdiff_eq_self (Finset.subset_univ Y)
    rwa [this]
  obtain ⟨i, hi, hnext⟩ := cycle_exit_nonempty N (Finset.univ \ Y) h_compl_nonempty h_compl_proper
  rw [Finset.mem_sdiff] at hi hnext
  have h_in : finNextOf N i ∈ Y := by
    by_contra h_out
    exact hnext ⟨Finset.mem_univ _, h_out⟩
  exact ⟨i, hi.2, h_in⟩

lemma cycleGraph_step_mem_boundary (N : Nat) [NeZero N] (hN : 3 ≤ N) (Y : Finset (Fin N))
    (i : Fin N) (hi : (i ∈ Y ∧ finNextOf N i ∉ Y) ∨ (i ∉ Y ∧ finNextOf N i ∈ Y)) :
    s(i, finNextOf N i) ∈ SimpleGraph.edgeBoundary (SimpleGraph.cycleGraph N) Y := by
  simp only [SimpleGraph.edgeBoundary, Finset.mem_filter]
  refine ⟨?_, ?_⟩
  · rw [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet]
    obtain ⟨m, hm⟩ : ∃ m, N = m + 2 := ⟨N - 2, by omega⟩
    subst N
    dsimp [SimpleGraph.cycleGraph]
    right
    ext
    rw [Fin.val_sub, Fin.coe_ofNat_eq_mod]
    dsimp [finNextOf]
    have h_mod1 : (1 : Nat) % (m + 2) = 1 := Nat.mod_eq_of_lt (by omega)
    have h_sub := nat_mod_sub_next (m + 2) i.val (by omega) i.isLt
    rw [h_sub, h_mod1]
  · rcases hi with ⟨hin, hout⟩ | ⟨hout, hin⟩
    · exact ⟨i, hin, finNextOf N i, hout, rfl⟩
    · exact ⟨finNextOf N i, hin, i, hout, Sym2.eq_swap⟩

lemma cycleGraph_boundary_card_ge_two (N : Nat) [NeZero N] (hN : 3 ≤ N) (Y : Finset (Fin N))
    (h1 : Y.Nonempty) (h2 : (Finset.univ \ Y).Nonempty) :
    2 ≤ (SimpleGraph.edgeBoundary (SimpleGraph.cycleGraph N) Y).card := by
  obtain ⟨i1, hi1_in, hi1_out⟩ := cycle_exit_nonempty N Y h1 h2
  obtain ⟨i2, hi2_out, hi2_in⟩ := cycle_enter_nonempty N Y h1 h2
  have hne_i : i1 ≠ i2 := by
    rintro rfl
    exact hi2_out hi1_in
  have he1 := cycleGraph_step_mem_boundary N hN Y i1 (Or.inl ⟨hi1_in, hi1_out⟩)
  have he2 := cycleGraph_step_mem_boundary N hN Y i2 (Or.inr ⟨hi2_out, hi2_in⟩)
  have hne_e : s(i1, finNextOf N i1) ≠ s(i2, finNextOf N i2) := by
    intro heq
    have := fin_step_edge_injective N hN heq
    exact hne_i this
  have hsub : {s(i1, finNextOf N i1), s(i2, finNextOf N i2)} ⊆ SimpleGraph.edgeBoundary (SimpleGraph.cycleGraph N) Y := by
    intro e he
    simp only [Finset.mem_insert, Finset.mem_singleton] at he
    rcases he with rfl | rfl <;> assumption
  have hcard := Finset.card_le_card hsub
  rw [Finset.card_pair hne_e] at hcard
  exact hcard

def ladderRungEdge (N : Nat) (v : Fin N × Fin 2) : Sym2 (Fin N × Fin 2) :=
  s(v, (v.1, 1 - v.2))

def ladderFwdEdge (N : Nat) [NeZero N] (v : Fin N × Fin 2) : Sym2 (Fin N × Fin 2) :=
  s(v, (finNextOf N v.1, v.2))

def ladderBwdEdge (N : Nat) [NeZero N] (v : Fin N × Fin 2) : Sym2 (Fin N × Fin 2) :=
  s(v, (finPrevOf N v.1, v.2))

lemma ladderRungEdge_mem_incident (N : Nat) (v : Fin N × Fin 2) :
    ladderRungEdge N v ∈ SimpleGraph.incident (circularLadder N) v := by
  rcases v with ⟨i, r⟩
  rw [SimpleGraph.incident, Finset.mem_filter]
  dsimp [ladderRungEdge]
  refine ⟨?_, ?_⟩
  · rw [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet]
    dsimp [circularLadder]
    rw [SimpleGraph.boxProd_adj]
    right
    have hr : r ≠ 1 - r := by fin_cases r <;> decide
    exact ⟨hr, rfl⟩
  · simp only [Sym2.mem_iff, true_or]

lemma ladderFwdEdge_mem_incident (N : Nat) [NeZero N] (hN : 3 ≤ N) (v : Fin N × Fin 2) :
    ladderFwdEdge N v ∈ SimpleGraph.incident (circularLadder N) v := by
  rcases v with ⟨i, r⟩
  rw [SimpleGraph.incident, Finset.mem_filter]
  dsimp [ladderFwdEdge]
  refine ⟨?_, ?_⟩
  · rw [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet]
    dsimp [circularLadder]
    rw [SimpleGraph.boxProd_adj]
    left
    refine ⟨?_, rfl⟩
    obtain ⟨m, hm⟩ : ∃ m, N = m + 2 := ⟨N - 2, by omega⟩
    subst N
    dsimp [SimpleGraph.cycleGraph]
    right
    ext
    rw [Fin.val_sub, Fin.coe_ofNat_eq_mod]
    dsimp [finNextOf]
    have h_mod1 : (1 : Nat) % (m + 2) = 1 := Nat.mod_eq_of_lt (by omega)
    have h_sub := nat_mod_sub_next (m + 2) i.val (by omega) i.isLt
    rw [h_sub, h_mod1]
  · simp only [Sym2.mem_iff, true_or]

lemma ladderBwdEdge_mem_incident (N : Nat) [NeZero N] (hN : 3 ≤ N) (v : Fin N × Fin 2) :
    ladderBwdEdge N v ∈ SimpleGraph.incident (circularLadder N) v := by
  rcases v with ⟨i, r⟩
  rw [SimpleGraph.incident, Finset.mem_filter]
  dsimp [ladderBwdEdge]
  refine ⟨?_, ?_⟩
  · rw [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet]
    dsimp [circularLadder]
    rw [SimpleGraph.boxProd_adj]
    left
    refine ⟨?_, rfl⟩
    obtain ⟨m, hm⟩ : ∃ m, N = m + 2 := ⟨N - 2, by omega⟩
    subst N
    dsimp [SimpleGraph.cycleGraph]
    left
    ext
    rw [Fin.val_sub, Fin.coe_ofNat_eq_mod]
    dsimp [finPrevOf]
    have h_mod1 : (1 : Nat) % (m + 2) = 1 := Nat.mod_eq_of_lt (by omega)
    have h_arith : (i.val + (m + 1)) = (i.val + (m + 2) - 1) := by omega
    rw [h_arith]
    have h_sub := nat_mod_sub_prev (m + 2) i.val (by omega) i.isLt
    rw [h_sub, h_mod1]
  · simp only [Sym2.mem_iff, true_or]

lemma ladderRungEdge_ne_ladderFwdEdge (N : Nat) [NeZero N] (v : Fin N × Fin 2) :
    ladderRungEdge N v ≠ ladderFwdEdge N v := by
  intro heq
  rcases v with ⟨i, s⟩
  dsimp [ladderRungEdge, ladderFwdEdge] at heq
  rw [Sym2.eq_iff] at heq
  rcases heq with ⟨_, h2⟩ | ⟨_, h2⟩
  · have h01 : (0 : Fin 2) ≠ 1 := by decide
    have h_snd : (1 : Fin 2) - s = s := congrArg Prod.snd h2
    fin_cases s
    · revert h_snd; decide
    · revert h_snd; decide
  · have h01 : (0 : Fin 2) ≠ 1 := by decide
    have h_snd : (1 : Fin 2) - s = s := congrArg Prod.snd h2
    fin_cases s
    · revert h_snd; decide
    · revert h_snd; decide

lemma ladderRungEdge_ne_ladderBwdEdge (N : Nat) [NeZero N] (v : Fin N × Fin 2) :
    ladderRungEdge N v ≠ ladderBwdEdge N v := by
  intro heq
  rcases v with ⟨i, s⟩
  dsimp [ladderRungEdge, ladderBwdEdge] at heq
  rw [Sym2.eq_iff] at heq
  rcases heq with ⟨_, h2⟩ | ⟨_, h2⟩
  · have h01 : (0 : Fin 2) ≠ 1 := by decide
    have h_snd : (1 : Fin 2) - s = s := congrArg Prod.snd h2
    fin_cases s
    · revert h_snd; decide
    · revert h_snd; decide
  · have h01 : (0 : Fin 2) ≠ 1 := by decide
    have h_snd : (1 : Fin 2) - s = s := congrArg Prod.snd h2
    fin_cases s
    · revert h_snd; decide
    · revert h_snd; decide

lemma ladderFwdEdge_ne_ladderBwdEdge (N : Nat) [NeZero N] (h4 : 4 ≤ N) (v : Fin N × Fin 2) :
    ladderFwdEdge N v ≠ ladderBwdEdge N v := by
  intro heq
  dsimp [ladderFwdEdge, ladderBwdEdge] at heq
  rw [Sym2.eq_iff] at heq
  rcases heq with ⟨_, h2⟩ | ⟨_, h2⟩
  · have heq_next : finNextOf N v.1 = finPrevOf N v.1 := congrArg Prod.fst h2
    have hv_next : (v.1.val + 1) % N = (v.1.val + N - 1) % N := congrArg Fin.val heq_next
    obtain ⟨m, hm⟩ : ∃ m, N = m + 4 := ⟨N - 4, by omega⟩
    subst N
    by_cases hlast : v.1.val + 1 = m + 4
    · rw [hlast, Nat.mod_self] at hv_next
      have : v.1.val = m + 3 := by omega
      rw [this] at hv_next
      have : (m + 3 + (m + 4) - 1) % (m + 4) = (m + 2) % (m + 4) := by
        have : m + 3 + (m + 4) - 1 = m + 2 + (m + 4) := by omega
        rw [this, Nat.add_mod_right]
      rw [this, Nat.mod_eq_of_lt (by omega)] at hv_next
      omega
    · have hlt1 : v.1.val + 1 < m + 4 := by omega
      rw [Nat.mod_eq_of_lt hlt1] at hv_next
      by_cases hzero : v.1.val = 0
      · rw [hzero, Nat.zero_add, Nat.mod_eq_of_lt (by omega)] at hv_next
        omega
      · have : v.1.val + (m + 4) - 1 = v.1.val - 1 + (m + 4) := by omega
        rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)] at hv_next
        omega
  · have heq1 : finNextOf N v.1 = v.1 := congrArg Prod.fst h2
    have hne : finNextOf N v.1 ≠ v.1 := by
      intro h
      have hv := congrArg Fin.val h
      dsimp [finNextOf] at hv
      obtain ⟨m, hm⟩ : ∃ m, N = m + 4 := ⟨N - 4, by omega⟩
      subst N
      by_cases hlast : v.1.val + 1 = m + 4
      · rw [hlast, Nat.mod_self] at hv; omega
      · rw [Nat.mod_eq_of_lt (by omega)] at hv; omega
    exact hne heq1

def ladderIncidentEdges (N : Nat) [NeZero N] (h4 : 4 ≤ N) (v : Fin N × Fin 2) :
    Fin 3 → {e // e ∈ SimpleGraph.incident (circularLadder N) v}
  | 0 => ⟨ladderRungEdge N v, ladderRungEdge_mem_incident N v⟩
  | 1 => if v.2 = 0 then
           ⟨ladderFwdEdge N v, ladderFwdEdge_mem_incident N (by omega) v⟩
         else
           ⟨ladderBwdEdge N v, ladderBwdEdge_mem_incident N (by omega) v⟩
  | 2 => if v.2 = 0 then
           ⟨ladderBwdEdge N v, ladderBwdEdge_mem_incident N (by omega) v⟩
         else
           ⟨ladderFwdEdge N v, ladderFwdEdge_mem_incident N (by omega) v⟩

lemma ladderIncidentEdges_injective (N : Nat) [NeZero N] (h4 : 4 ≤ N) (v : Fin N × Fin 2) :
    Function.Injective (ladderIncidentEdges N h4 v) := by
  intro a b h
  fin_cases a <;> fin_cases b <;> try rfl
  all_goals
    dsimp [ladderIncidentEdges] at h
    split_ifs at h with h0 <;>
    · injection h with h'
      first
      | exact (ladderRungEdge_ne_ladderFwdEdge N v h').elim
      | exact (ladderRungEdge_ne_ladderFwdEdge N v h'.symm).elim
      | exact (ladderRungEdge_ne_ladderBwdEdge N v h').elim
      | exact (ladderRungEdge_ne_ladderBwdEdge N v h'.symm).elim
      | exact (ladderFwdEdge_ne_ladderBwdEdge N h4 v h').elim
      | exact (ladderFwdEdge_ne_ladderBwdEdge N h4 v h'.symm).elim

noncomputable def macroExpansion_incidentEdgeEquiv (a c r : Nat)
    (h4 : 4 ≤ macroColumnCount a c r)
    [NeZero (macroColumnCount a c r)]
    (v : {x : Fin (macroColumnCount a c r) × Fin 2 //
      x ∈ macroExpansionBaseSet a c r}) :
    {e : Sym2 (Fin (macroColumnCount a c r) × Fin 2) //
      e ∈ SimpleGraph.incident (circularLadder (macroColumnCount a c r)) v.1} ≃ Fin 3 := by
  let N := macroColumnCount a c r
  have hbij : Function.Bijective (ladderIncidentEdges N h4 v.1) := by
    apply (Fintype.bijective_iff_injective_and_card (ladderIncidentEdges N h4 v.1)).mpr
    refine ⟨ladderIncidentEdges_injective N h4 v.1, ?_⟩
    rw [Fintype.card_coe, circularLadder_cubic N h4 v.1]
    rfl
  exact (Equiv.ofBijective (ladderIncidentEdges N h4 v.1) hbij).symm

lemma macroExpansion_incidentEdgeEquiv_apply_rung (a c r : Nat)
    (h4 : 4 ≤ macroColumnCount a c r)
    [NeZero (macroColumnCount a c r)]
    (v : {x : Fin (macroColumnCount a c r) × Fin 2 //
      x ∈ macroExpansionBaseSet a c r}) :
    macroExpansion_incidentEdgeEquiv a c r h4 v
      ⟨ladderRungEdge (macroColumnCount a c r) v.1, ladderRungEdge_mem_incident (macroColumnCount a c r) v.1⟩ = 0 := by
  let N := macroColumnCount a c r
  have heq : (⟨ladderRungEdge N v.1, ladderRungEdge_mem_incident N v.1⟩ : {e // e ∈ SimpleGraph.incident (circularLadder N) v.1}) =
             ladderIncidentEdges N h4 v.1 0 := rfl
  rw [heq]
  dsimp [macroExpansion_incidentEdgeEquiv]
  exact Equiv.symm_apply_apply (Equiv.ofBijective (ladderIncidentEdges N h4 v.1) _) 0

lemma macroExpansion_incidentEdgeEquiv_apply_fwd (a c r : Nat)
    (h4 : 4 ≤ macroColumnCount a c r)
    [NeZero (macroColumnCount a c r)]
    (v : {x : Fin (macroColumnCount a c r) × Fin 2 //
      x ∈ macroExpansionBaseSet a c r}) :
    macroExpansion_incidentEdgeEquiv a c r h4 v
      ⟨ladderFwdEdge (macroColumnCount a c r) v.1, ladderFwdEdge_mem_incident (macroColumnCount a c r) (by omega) v.1⟩ =
      if v.1.2 = 0 then 1 else 2 := by
  let N := macroColumnCount a c r
  dsimp [macroExpansion_incidentEdgeEquiv]
  split_ifs with h0
  · have heq : (⟨ladderFwdEdge N v.1, ladderFwdEdge_mem_incident N (by omega) v.1⟩ : {e // e ∈ SimpleGraph.incident (circularLadder N) v.1}) =
               ladderIncidentEdges N h4 v.1 1 := by
      dsimp [ladderIncidentEdges]; rw [ite_eq_left h0]
    rw [heq]
    exact Equiv.symm_apply_apply (Equiv.ofBijective (ladderIncidentEdges N h4 v.1) _) 1
  · have heq : (⟨ladderFwdEdge N v.1, ladderFwdEdge_mem_incident N (by omega) v.1⟩ : {e // e ∈ SimpleGraph.incident (circularLadder N) v.1}) =
               ladderIncidentEdges N h4 v.1 2 := by
      dsimp [ladderIncidentEdges]; rw [ite_eq_right h0]
    rw [heq]
    exact Equiv.symm_apply_apply (Equiv.ofBijective (ladderIncidentEdges N h4 v.1) _) 2

lemma macroExpansion_incidentEdgeEquiv_apply_bwd (a c r : Nat)
    (h4 : 4 ≤ macroColumnCount a c r)
    [NeZero (macroColumnCount a c r)]
    (v : {x : Fin (macroColumnCount a c r) × Fin 2 //
      x ∈ macroExpansionBaseSet a c r}) :
    macroExpansion_incidentEdgeEquiv a c r h4 v
      ⟨ladderBwdEdge (macroColumnCount a c r) v.1, ladderBwdEdge_mem_incident (macroColumnCount a c r) (by omega) v.1⟩ =
      if v.1.2 = 0 then 2 else 1 := by
  let N := macroColumnCount a c r
  dsimp [macroExpansion_incidentEdgeEquiv]
  split_ifs with h0
  · have heq : (⟨ladderBwdEdge N v.1, ladderBwdEdge_mem_incident N (by omega) v.1⟩ : {e // e ∈ SimpleGraph.incident (circularLadder N) v.1}) =
               ladderIncidentEdges N h4 v.1 2 := by
      dsimp [ladderIncidentEdges]; rw [ite_eq_left h0]
    rw [heq]
    exact Equiv.symm_apply_apply (Equiv.ofBijective (ladderIncidentEdges N h4 v.1) _) 2
  · have heq : (⟨ladderBwdEdge N v.1, ladderBwdEdge_mem_incident N (by omega) v.1⟩ : {e // e ∈ SimpleGraph.incident (circularLadder N) v.1}) =
               ladderIncidentEdges N h4 v.1 1 := by
      dsimp [ladderIncidentEdges]; rw [ite_eq_right h0]
    rw [heq]
    exact Equiv.symm_apply_apply (Equiv.ofBijective (ladderIncidentEdges N h4 v.1) _) 1

def columnEquivT (a c r : Nat) (i : Fin (macroColumnCount a c r))
    (hk : macroWord a c r i = .T) :
    (Fin 9 ⊕ Unit) ≃
      ({row : Fin 2 // (i, row) ∈ macroExpansionBaseSet a c r} × Fin 9) ⊕
      {row : Fin 2 // (i, row) ∉ macroExpansionBaseSet a c r} where
  toFun
    | Sum.inl u => Sum.inl (⟨0, by rw [macroExpansionBaseSet_mem_iff]; exact Or.inl ⟨hk, rfl⟩⟩, u)
    | Sum.inr () => Sum.inr ⟨1, by
        rw [macroExpansionBaseSet_mem_iff]
        intro h; rcases h with ⟨hT, heq⟩ | ⟨hB, _⟩
        · exact Fin.zero_ne_one heq.symm
        · rw [hk] at hB; cases hB⟩
  invFun
    | Sum.inl (_, u) => Sum.inl u
    | Sum.inr _ => Sum.inr ()
  left_inv
    | Sum.inl u => rfl
    | Sum.inr () => rfl
  right_inv
    | Sum.inl (⟨row, hv⟩, u) => by
        have : row = 0 := by
          rw [macroExpansionBaseSet_mem_iff] at hv
          rcases hv with ⟨_, rfl⟩ | ⟨hB, _⟩
          · rfl
          · rw [hk] at hB; cases hB
        subst this; rfl
    | Sum.inr ⟨row, hw⟩ => by
        have : row = 1 := by
          have h_not := hw
          rw [macroExpansionBaseSet_mem_iff] at h_not
          push Not at h_not
          have := h_not.1 hk
          fin_cases row <;> [contradiction; rfl]
        subst this; rfl

def columnEquivB (a c r : Nat) (i : Fin (macroColumnCount a c r))
    (hk : macroWord a c r i = .B) :
    (Fin 9 ⊕ Unit) ≃
      ({row : Fin 2 // (i, row) ∈ macroExpansionBaseSet a c r} × Fin 9) ⊕
      {row : Fin 2 // (i, row) ∉ macroExpansionBaseSet a c r} where
  toFun
    | Sum.inl u => Sum.inl (⟨1, by rw [macroExpansionBaseSet_mem_iff]; exact Or.inr ⟨hk, rfl⟩⟩, u)
    | Sum.inr () => Sum.inr ⟨0, by
        rw [macroExpansionBaseSet_mem_iff]
        intro h; rcases h with ⟨hT, _⟩ | ⟨hB, heq⟩
        · rw [hk] at hT; cases hT
        · exact Fin.zero_ne_one heq⟩
  invFun
    | Sum.inl (_, u) => Sum.inl u
    | Sum.inr _ => Sum.inr ()
  left_inv
    | Sum.inl u => rfl
    | Sum.inr () => rfl
  right_inv
    | Sum.inl (⟨row, hv⟩, u) => by
        have : row = 1 := by
          rw [macroExpansionBaseSet_mem_iff] at hv
          rcases hv with ⟨hT, _⟩ | ⟨_, rfl⟩
          · rw [hk] at hT; cases hT
          · rfl
        subst this; rfl
    | Sum.inr ⟨row, hw⟩ => by
        have : row = 0 := by
          have h_not := hw
          rw [macroExpansionBaseSet_mem_iff] at h_not
          push Not at h_not
          have := h_not.2 hk
          fin_cases row <;> [rfl; contradiction]
        subst this; rfl

def columnEquivR (a c r : Nat) (i : Fin (macroColumnCount a c r))
    (hk : macroWord a c r i = .R) :
    Fin 2 ≃
      ({row : Fin 2 // (i, row) ∈ macroExpansionBaseSet a c r} × Fin 9) ⊕
      {row : Fin 2 // (i, row) ∉ macroExpansionBaseSet a c r} where
  toFun row := Sum.inr ⟨row, by
    rw [macroExpansionBaseSet_mem_iff]
    intro h; rcases h with ⟨hT, _⟩ | ⟨hB, _⟩
    · rw [hk] at hT; cases hT
    · rw [hk] at hB; cases hB⟩
  invFun
    | Sum.inl (⟨_, hv⟩, _) => by
        exfalso
        rw [macroExpansionBaseSet_mem_iff] at hv
        rcases hv with ⟨hT, _⟩ | ⟨hB, _⟩
        · rw [hk] at hT; cases hT
        · rw [hk] at hB; cases hB
    | Sum.inr ⟨row, _⟩ => row
  left_inv row := rfl
  right_inv
    | Sum.inl (⟨row, hv⟩, _) => by
        exfalso
        rw [macroExpansionBaseSet_mem_iff] at hv
        rcases hv with ⟨hT, _⟩ | ⟨hB, _⟩
        · rw [hk] at hT; cases hT
        · rw [hk] at hB; cases hB
    | Sum.inr ⟨row, hw⟩ => rfl

def columnEquivOfKind (a c r : Nat) (i : Fin (macroColumnCount a c r)) :
    (k : ColumnKind) → (hk : macroWord a c r i = k) →
    ColumnVertex k ≃
      ({row : Fin 2 // (i, row) ∈ macroExpansionBaseSet a c r} × Fin 9) ⊕
      {row : Fin 2 // (i, row) ∉ macroExpansionBaseSet a c r}
  | .T, hk => columnEquivT a c r i hk
  | .B, hk => columnEquivB a c r i hk
  | .R, hk => columnEquivR a c r i hk

def columnEquiv (a c r : Nat) (i : Fin (macroColumnCount a c r)) :
    ColumnVertex (macroWord a c r i) ≃
      ({row : Fin 2 // (i, row) ∈ macroExpansionBaseSet a c r} × Fin 9) ⊕
      {row : Fin 2 // (i, row) ∉ macroExpansionBaseSet a c r} :=
  columnEquivOfKind a c r i (macroWord a c r i) rfl

def columnApply (a c r : Nat) (i : Fin (macroColumnCount a c r))
    (k : ColumnKind) (hk : macroWord a c r i = k) (w : ColumnVertex k) :
    ({row : Fin 2 // (i, row) ∈ macroExpansionBaseSet a c r} × Fin 9) ⊕
    {row : Fin 2 // (i, row) ∉ macroExpansionBaseSet a c r} :=
  columnEquivOfKind a c r i k hk w

lemma columnApply_congr (a c r : Nat) (i : Fin (macroColumnCount a c r))
    {k1 k2 : ColumnKind} (heq : k1 = k2) (hk1 : macroWord a c r i = k1) (hk2 : macroWord a c r i = k2) (w1 : ColumnVertex k1) :
    columnApply a c r i k1 hk1 w1 = columnApply a c r i k2 hk2 (heq ▸ w1) := by
  cases heq; rfl

lemma columnEquiv_apply_T (a c r : Nat) (i : Fin (macroColumnCount a c r)) (h : macroWord a c r i = .T) (v : ColumnVertex .T) :
    columnEquiv a c r i (h.symm ▸ v) = columnEquivT a c r i h v := by
  have hc := columnApply_congr a c r i h.symm h rfl v
  exact hc.symm

lemma columnEquiv_apply_B (a c r : Nat) (i : Fin (macroColumnCount a c r)) (h : macroWord a c r i = .B) (v : ColumnVertex .B) :
    columnEquiv a c r i (h.symm ▸ v) = columnEquivB a c r i h v := by
  have hc := columnApply_congr a c r i h.symm h rfl v
  exact hc.symm

lemma columnEquiv_apply_R (a c r : Nat) (i : Fin (macroColumnCount a c r)) (h : macroWord a c r i = .R) (v : ColumnVertex .R) :
    columnEquiv a c r i (h.symm ▸ v) = columnEquivR a c r i h v := by
  have hc := columnApply_congr a c r i h.symm h rfl v
  exact hc.symm

noncomputable def macroExpansion_vertexEquiv (a c r : Nat)
    (_hN : 0 < macroColumnCount a c r) :
    WordVertex (macroWord a c r) ≃
      PetersenExpansionVertex (macroExpansionBaseSet a c r) where
  toFun x :=
    match columnEquiv a c r x.1 x.2 with
    | Sum.inl (⟨row, hv⟩, u) => .pole ⟨(x.1, row), hv⟩ u
    | Sum.inr ⟨row, hw⟩ => .base ⟨(x.1, row), hw⟩
  invFun
    | .pole ⟨(i, row), hv⟩ u => ⟨i, (columnEquiv a c r i).symm (Sum.inl (⟨row, hv⟩, u))⟩
    | .base ⟨(i, row), hw⟩ => ⟨i, (columnEquiv a c r i).symm (Sum.inr ⟨row, hw⟩)⟩
  left_inv := by
    rintro ⟨i, u⟩
    dsimp
    generalize heq : columnEquiv a c r i u = res
    have hinv := (columnEquiv a c r i).symm_apply_apply u
    cases res with
    | inl p =>
        rcases p with ⟨⟨row, hv⟩, u'⟩
        dsimp
        have : (⟨i, (columnEquiv a c r i).symm (Sum.inl (⟨row, hv⟩, u'))⟩ : WordVertex (macroWord a c r)) =
               ⟨i, (columnEquiv a c r i).symm (columnEquiv a c r i u)⟩ := by
          congr 1
          exact congrArg (columnEquiv a c r i).symm heq.symm
        rw [this, hinv]
    | inr w =>
        rcases w with ⟨row, hw⟩
        dsimp
        have : (⟨i, (columnEquiv a c r i).symm (Sum.inr ⟨row, hw⟩)⟩ : WordVertex (macroWord a c r)) =
               ⟨i, (columnEquiv a c r i).symm (columnEquiv a c r i u)⟩ := by
          congr 1
          exact congrArg (columnEquiv a c r i).symm heq.symm
        rw [this, hinv]
  right_inv
    | .pole ⟨(i, row), hv⟩ u => by
        dsimp
        rw [(columnEquiv a c r i).apply_symm_apply (Sum.inl (⟨row, hv⟩, u))]
    | .base ⟨(i, row), hw⟩ => by
        dsimp
        rw [(columnEquiv a c r i).apply_symm_apply (Sum.inr ⟨row, hw⟩)]

lemma not_mem_macroExpansionBaseSet_of_R (a c r : Nat) (i : Fin (macroColumnCount a c r))
    (row : Fin 2) (h : macroWord a c r i = .R) : (i, row) ∉ macroExpansionBaseSet a c r := by
  rw [macroExpansionBaseSet_mem_iff]
  rintro (⟨h1, _⟩ | ⟨h1, _⟩) <;> { rw [h] at h1; cases h1 }

lemma forwardRail_eq_T (W : ColumnKind) (h : W = .T) (s : Fin 2) :
    forwardRail W s = (h.symm ▸ forwardRail .T s) := by
  cases h; rfl

lemma backwardRail_eq_T (W : ColumnKind) (h : W = .T) (s : Fin 2) :
    backwardRail W s = (h.symm ▸ backwardRail .T s) := by
  cases h; rfl

lemma forwardRail_eq_B (W : ColumnKind) (h : W = .B) (s : Fin 2) :
    forwardRail W s = (h.symm ▸ forwardRail .B s) := by
  cases h; rfl

lemma backwardRail_eq_B (W : ColumnKind) (h : W = .B) (s : Fin 2) :
    backwardRail W s = (h.symm ▸ backwardRail .B s) := by
  cases h; rfl

lemma forwardRail_eq_R (W : ColumnKind) (h : W = .R) (s : Fin 2) :
    forwardRail W s = (h.symm ▸ forwardRail .R s) := by
  cases h; rfl

lemma backwardRail_eq_R (W : ColumnKind) (h : W = .R) (s : Fin 2) :
    backwardRail W s = (h.symm ▸ backwardRail .R s) := by
  cases h; rfl

lemma columnEquiv_forwardRail_T (a c r : Nat) (i : Fin (macroColumnCount a c r)) (hk : macroWord a c r i = .T) (s : Fin 2) :
    columnEquiv a c r i (forwardRail (macroWord a c r i) s) =
      if s = 0 then
        Sum.inl (⟨0, by rw [macroExpansionBaseSet_mem_iff]; exact Or.inl ⟨hk, rfl⟩⟩, poleTerminal 1)
      else
        Sum.inr ⟨1, by
          rw [macroExpansionBaseSet_mem_iff]
          rintro (⟨_h1, heq⟩ | ⟨h1, _⟩)
          · exact Fin.zero_ne_one heq.symm
          · rw [hk] at h1; cases h1⟩ := by
  rw [forwardRail_eq_T (macroWord a c r i) hk s]
  rw [columnEquiv_apply_T a c r i hk (forwardRail .T s)]
  fin_cases s <;> rfl

lemma columnEquiv_backwardRail_T (a c r : Nat) (i : Fin (macroColumnCount a c r)) (hk : macroWord a c r i = .T) (s : Fin 2) :
    columnEquiv a c r i (backwardRail (macroWord a c r i) s) =
      if s = 0 then
        Sum.inl (⟨0, by rw [macroExpansionBaseSet_mem_iff]; exact Or.inl ⟨hk, rfl⟩⟩, poleTerminal 2)
      else
        Sum.inr ⟨1, by
          rw [macroExpansionBaseSet_mem_iff]
          rintro (⟨_h1, heq⟩ | ⟨h1, _⟩)
          · exact Fin.zero_ne_one heq.symm
          · rw [hk] at h1; cases h1⟩ := by
  rw [backwardRail_eq_T (macroWord a c r i) hk s]
  rw [columnEquiv_apply_T a c r i hk (backwardRail .T s)]
  fin_cases s <;> rfl

lemma columnEquiv_forwardRail_B (a c r : Nat) (i : Fin (macroColumnCount a c r)) (hk : macroWord a c r i = .B) (s : Fin 2) :
    columnEquiv a c r i (forwardRail (macroWord a c r i) s) =
      if s = 1 then
        Sum.inl (⟨1, by rw [macroExpansionBaseSet_mem_iff]; exact Or.inr ⟨hk, rfl⟩⟩, poleTerminal 2)
      else
        Sum.inr ⟨0, by
          rw [macroExpansionBaseSet_mem_iff]
          rintro (⟨h1, _⟩ | ⟨_h1, heq⟩)
          · rw [hk] at h1; cases h1
          · exact Fin.zero_ne_one heq⟩ := by
  rw [forwardRail_eq_B (macroWord a c r i) hk s]
  rw [columnEquiv_apply_B a c r i hk (forwardRail .B s)]
  fin_cases s <;> rfl

lemma columnEquiv_backwardRail_B (a c r : Nat) (i : Fin (macroColumnCount a c r)) (hk : macroWord a c r i = .B) (s : Fin 2) :
    columnEquiv a c r i (backwardRail (macroWord a c r i) s) =
      if s = 1 then
        Sum.inl (⟨1, by rw [macroExpansionBaseSet_mem_iff]; exact Or.inr ⟨hk, rfl⟩⟩, poleTerminal 1)
      else
        Sum.inr ⟨0, by
          rw [macroExpansionBaseSet_mem_iff]
          rintro (⟨h1, _⟩ | ⟨_h1, heq⟩)
          · rw [hk] at h1; cases h1
          · exact Fin.zero_ne_one heq⟩ := by
  rw [backwardRail_eq_B (macroWord a c r i) hk s]
  rw [columnEquiv_apply_B a c r i hk (backwardRail .B s)]
  fin_cases s <;> rfl

lemma columnEquiv_forwardRail_R (a c r : Nat) (i : Fin (macroColumnCount a c r)) (hk : macroWord a c r i = .R) (s : Fin 2) :
    columnEquiv a c r i (forwardRail (macroWord a c r i) s) =
      Sum.inr ⟨s, not_mem_macroExpansionBaseSet_of_R a c r i s hk⟩ := by
  rw [forwardRail_eq_R (macroWord a c r i) hk s]
  rw [columnEquiv_apply_R a c r i hk (forwardRail .R s)]
  fin_cases s <;> rfl

lemma columnEquiv_backwardRail_R (a c r : Nat) (i : Fin (macroColumnCount a c r)) (hk : macroWord a c r i = .R) (s : Fin 2) :
    columnEquiv a c r i (backwardRail (macroWord a c r i) s) =
      Sum.inr ⟨s, not_mem_macroExpansionBaseSet_of_R a c r i s hk⟩ := by
  rw [backwardRail_eq_R (macroWord a c r i) hk s]
  rw [columnEquiv_apply_R a c r i hk (backwardRail .R s)]
  fin_cases s <;> rfl

lemma columnEquiv_forwardRail_T_zero (a c r : Nat) (i : Fin (macroColumnCount a c r)) (hk : macroWord a c r i = .T) :
    columnEquiv a c r i (forwardRail (macroWord a c r i) 0) =
      Sum.inl (⟨0, by rw [macroExpansionBaseSet_mem_iff]; exact Or.inl ⟨hk, rfl⟩⟩, poleTerminal 1) := by
  have := columnEquiv_forwardRail_T a c r i hk 0
  simpa using this

lemma columnEquiv_forwardRail_T_one (a c r : Nat) (i : Fin (macroColumnCount a c r)) (hk : macroWord a c r i = .T) :
    columnEquiv a c r i (forwardRail (macroWord a c r i) 1) =
      Sum.inr ⟨1, by
        rw [macroExpansionBaseSet_mem_iff]
        rintro (⟨_h1, heq⟩ | ⟨h1, _⟩)
        · exact Fin.zero_ne_one heq.symm
        · rw [hk] at h1; cases h1⟩ := by
  have := columnEquiv_forwardRail_T a c r i hk 1
  simpa using this

lemma columnEquiv_backwardRail_T_zero (a c r : Nat) (i : Fin (macroColumnCount a c r)) (hk : macroWord a c r i = .T) :
    columnEquiv a c r i (backwardRail (macroWord a c r i) 0) =
      Sum.inl (⟨0, by rw [macroExpansionBaseSet_mem_iff]; exact Or.inl ⟨hk, rfl⟩⟩, poleTerminal 2) := by
  have := columnEquiv_backwardRail_T a c r i hk 0
  simpa using this

lemma columnEquiv_backwardRail_T_one (a c r : Nat) (i : Fin (macroColumnCount a c r)) (hk : macroWord a c r i = .T) :
    columnEquiv a c r i (backwardRail (macroWord a c r i) 1) =
      Sum.inr ⟨1, by
        rw [macroExpansionBaseSet_mem_iff]
        rintro (⟨_h1, heq⟩ | ⟨h1, _⟩)
        · exact Fin.zero_ne_one heq.symm
        · rw [hk] at h1; cases h1⟩ := by
  have := columnEquiv_backwardRail_T a c r i hk 1
  simpa using this

lemma columnEquiv_forwardRail_B_zero (a c r : Nat) (i : Fin (macroColumnCount a c r)) (hk : macroWord a c r i = .B) :
    columnEquiv a c r i (forwardRail (macroWord a c r i) 0) =
      Sum.inr ⟨0, by
        rw [macroExpansionBaseSet_mem_iff]
        rintro (⟨h1, _⟩ | ⟨_h1, heq⟩)
        · rw [hk] at h1; cases h1
        · exact Fin.zero_ne_one heq⟩ := by
  have := columnEquiv_forwardRail_B a c r i hk 0
  simpa using this

lemma columnEquiv_forwardRail_B_one (a c r : Nat) (i : Fin (macroColumnCount a c r)) (hk : macroWord a c r i = .B) :
    columnEquiv a c r i (forwardRail (macroWord a c r i) 1) =
      Sum.inl (⟨1, by rw [macroExpansionBaseSet_mem_iff]; exact Or.inr ⟨hk, rfl⟩⟩, poleTerminal 2) := by
  have := columnEquiv_forwardRail_B a c r i hk 1
  simpa using this

lemma columnEquiv_backwardRail_B_zero (a c r : Nat) (i : Fin (macroColumnCount a c r)) (hk : macroWord a c r i = .B) :
    columnEquiv a c r i (backwardRail (macroWord a c r i) 0) =
      Sum.inr ⟨0, by
        rw [macroExpansionBaseSet_mem_iff]
        rintro (⟨h1, _⟩ | ⟨_h1, heq⟩)
        · rw [hk] at h1; cases h1
        · exact Fin.zero_ne_one heq⟩ := by
  have := columnEquiv_backwardRail_B a c r i hk 0
  simpa using this

lemma columnEquiv_backwardRail_B_one (a c r : Nat) (i : Fin (macroColumnCount a c r)) (hk : macroWord a c r i = .B) :
    columnEquiv a c r i (backwardRail (macroWord a c r i) 1) =
      Sum.inl (⟨1, by rw [macroExpansionBaseSet_mem_iff]; exact Or.inr ⟨hk, rfl⟩⟩, poleTerminal 1) := by
  have := columnEquiv_backwardRail_B a c r i hk 1
  simpa using this

lemma columnEquiv_forwardRail_R_zero (a c r : Nat) (i : Fin (macroColumnCount a c r)) (hk : macroWord a c r i = .R) :
    columnEquiv a c r i (forwardRail (macroWord a c r i) 0) =
      Sum.inr ⟨0, not_mem_macroExpansionBaseSet_of_R a c r i 0 hk⟩ :=
  columnEquiv_forwardRail_R a c r i hk 0

lemma columnEquiv_forwardRail_R_one (a c r : Nat) (i : Fin (macroColumnCount a c r)) (hk : macroWord a c r i = .R) :
    columnEquiv a c r i (forwardRail (macroWord a c r i) 1) =
      Sum.inr ⟨1, not_mem_macroExpansionBaseSet_of_R a c r i 1 hk⟩ :=
  columnEquiv_forwardRail_R a c r i hk 1

lemma columnEquiv_backwardRail_R_zero (a c r : Nat) (i : Fin (macroColumnCount a c r)) (hk : macroWord a c r i = .R) :
    columnEquiv a c r i (backwardRail (macroWord a c r i) 0) =
      Sum.inr ⟨0, not_mem_macroExpansionBaseSet_of_R a c r i 0 hk⟩ :=
  columnEquiv_backwardRail_R a c r i hk 0

lemma columnEquiv_backwardRail_R_one (a c r : Nat) (i : Fin (macroColumnCount a c r)) (hk : macroWord a c r i = .R) :
    columnEquiv a c r i (backwardRail (macroWord a c r i) 1) =
      Sum.inr ⟨1, not_mem_macroExpansionBaseSet_of_R a c r i 1 hk⟩ :=
  columnEquiv_backwardRail_R a c r i hk 1

lemma columnEquiv_apply_T_inl (a c r : Nat) (i : Fin (macroColumnCount a c r))
    (hk : macroWord a c r i = .T) (u : Fin 9) :
    columnEquiv a c r i (hk.symm ▸ Sum.inl u) =
      Sum.inl (⟨0, by rw [macroExpansionBaseSet_mem_iff]; exact Or.inl ⟨hk, rfl⟩⟩, u) := by
  rw [columnEquiv_apply_T a c r i hk (Sum.inl u)]
  rfl

lemma columnEquiv_apply_T_inr (a c r : Nat) (i : Fin (macroColumnCount a c r))
    (hk : macroWord a c r i = .T) :
    columnEquiv a c r i (hk.symm ▸ Sum.inr ()) =
      Sum.inr ⟨1, by
        rw [macroExpansionBaseSet_mem_iff]
        rintro (⟨_h1, heq⟩ | ⟨h1, _⟩)
        · exact Fin.zero_ne_one heq.symm
        · rw [hk] at h1; cases h1⟩ := by
  rw [columnEquiv_apply_T a c r i hk (Sum.inr ())]
  rfl

lemma columnEquiv_apply_B_inl (a c r : Nat) (i : Fin (macroColumnCount a c r))
    (hk : macroWord a c r i = .B) (u : Fin 9) :
    columnEquiv a c r i (hk.symm ▸ Sum.inl u) =
      Sum.inl (⟨1, by rw [macroExpansionBaseSet_mem_iff]; exact Or.inr ⟨hk, rfl⟩⟩, u) := by
  rw [columnEquiv_apply_B a c r i hk (Sum.inl u)]
  rfl

lemma columnEquiv_apply_B_inr (a c r : Nat) (i : Fin (macroColumnCount a c r))
    (hk : macroWord a c r i = .B) :
    columnEquiv a c r i (hk.symm ▸ Sum.inr ()) =
      Sum.inr ⟨0, by
        rw [macroExpansionBaseSet_mem_iff]
        rintro (⟨h1, _⟩ | ⟨_h1, heq⟩)
        · rw [hk] at h1; cases h1
        · exact Fin.zero_ne_one heq⟩ := by
  rw [columnEquiv_apply_B a c r i hk (Sum.inr ())]
  rfl

lemma columnEquiv_apply_R_0 (a c r : Nat) (i : Fin (macroColumnCount a c r))
    (hk : macroWord a c r i = .R) :
    columnEquiv a c r i (hk.symm ▸ (0 : Fin 2)) =
      Sum.inr ⟨(0 : Fin 2), not_mem_macroExpansionBaseSet_of_R a c r i 0 hk⟩ := by
  rw [columnEquiv_apply_R a c r i hk (0 : Fin 2)]
  rfl

lemma columnEquiv_apply_R_1 (a c r : Nat) (i : Fin (macroColumnCount a c r))
    (hk : macroWord a c r i = .R) :
    columnEquiv a c r i (hk.symm ▸ (1 : Fin 2)) =
      Sum.inr ⟨(1 : Fin 2), not_mem_macroExpansionBaseSet_of_R a c r i 1 hk⟩ := by
  rw [columnEquiv_apply_R a c r i hk (1 : Fin 2)]
  rfl

lemma poleEdges_loopless (u : Fin 9) : s(u, u) ∉ poleEdges.toFinset := by
  revert u; decide

lemma columnInternalRelRaw_irrefl (k : ColumnKind) (u : ColumnVertex k) :
    ¬ columnInternalRelRaw k u u := by
  cases k with
  | T =>
      rintro (h | ⟨h1, h2⟩ | ⟨h1, h2⟩)
      · cases u with
        | inl u' =>
            dsimp [poleAndRungRel] at h
            exact poleEdges_loopless u' h
        | inr u' => exact h
      · rw [h1] at h2; cases h2
      · rw [h1] at h2; cases h2
  | B =>
      rintro (h | ⟨h1, h2⟩ | ⟨h1, h2⟩)
      · cases u with
        | inl u' =>
            dsimp [poleAndRungRel] at h
            exact poleEdges_loopless u' h
        | inr u' => exact h
      · rw [h1] at h2; cases h2
      · rw [h1] at h2; cases h2
  | R =>
      rintro (⟨h1, h2⟩ | ⟨h1, h2⟩) <;> { rw [h1] at h2; cases h2 }

lemma eq_cast_symm_T (W : ColumnKind) (h : W = .T) (u : ColumnVertex W) :
    u = (h.symm ▸ (h ▸ u)) := by
  cases h; rfl

lemma eq_cast_symm_B (W : ColumnKind) (h : W = .B) (u : ColumnVertex W) :
    u = (h.symm ▸ (h ▸ u)) := by
  cases h; rfl

lemma eq_cast_symm_R (W : ColumnKind) (h : W = .R) (u : ColumnVertex W) :
    u = (h.symm ▸ (h ▸ u)) := by
  cases h; rfl

lemma rel_cast_T (W : ColumnKind) (h : W = .T) (u v : ColumnVertex W) :
    columnInternalRelRaw W u v = columnInternalRelRaw .T (h ▸ u) (h ▸ v) := by
  cases h; rfl

lemma rel_cast_B (W : ColumnKind) (h : W = .B) (u v : ColumnVertex W) :
    columnInternalRelRaw W u v = columnInternalRelRaw .B (h ▸ u) (h ▸ v) := by
  cases h; rfl

lemma rel_cast_R (W : ColumnKind) (h : W = .R) (u v : ColumnVertex W) :
    columnInternalRelRaw W u v = columnInternalRelRaw .R (h ▸ u) (h ▸ v) := by
  cases h; rfl

lemma macroExpansion_internal_pole_adjacency (a c r : Nat)
    (hN : 0 < macroColumnCount a c r)
    (h4 : 4 ≤ macroColumnCount a c r)
    [NeZero (macroColumnCount a c r)]
    (u v : WordVertex (macroWord a c r)) :
    wordColumnInternalRel (macroWord a c r) u v →
      (petersenExpansion (circularLadder (macroColumnCount a c r))
        (macroExpansionBaseSet a c r)
        (fun z => macroExpansion_incidentEdgeEquiv a c r h4 z)).Adj
        (macroExpansion_vertexEquiv a c r hN u)
        (macroExpansion_vertexEquiv a c r hN v) := by
  rintro ⟨i, u_col, v_col, hrel, rfl, rfl⟩
  dsimp [petersenExpansion]
  rw [SimpleGraph.fromRel_adj]
  refine ⟨?_, Or.inl ?_⟩
  · intro heq
    have h_inj := (macroExpansion_vertexEquiv a c r hN).injective heq
    injection h_inj with _ h_col
    have h_col' : u_col = v_col := h_col
    subst h_col'
    exact columnInternalRelRaw_irrefl (macroWord a c r i) u_col hrel
  · have hk : macroWord a c r i = .T ∨ macroWord a c r i = .B ∨ macroWord a c r i = .R := by
      cases macroWord a c r i <;> simp
    rcases hk with hk | hk | hk
    · -- T
      have hu_eq := eq_cast_symm_T (macroWord a c r i) hk u_col
      have hv_eq := eq_cast_symm_T (macroWord a c r i) hk v_col
      have hrel' : columnInternalRelRaw .T (hk ▸ u_col) (hk ▸ v_col) := by
        rw [← rel_cast_T (macroWord a c r i) hk u_col v_col]; exact hrel
      dsimp [columnInternalRelRaw, poleAndRungRel] at hrel'
      rcases hrel' with (h_pole | ⟨hu_term, hv_unit⟩ | ⟨hu_unit, hv_term⟩)
      · rcases h1 : (hk ▸ u_col) with u' | u' <;> rcases h2 : (hk ▸ v_col) with v' | v' <;>
          rw [h1, h2] at h_pole <;> try cases h_pole
        dsimp [macroExpansion_vertexEquiv]
        rw [hu_eq, hv_eq, h1, h2]
        rw [columnEquiv_apply_T_inl a c r i hk u']
        rw [columnEquiv_apply_T_inl a c r i hk v']
        dsimp [petersenExpansionRel]
        rw [ite_eq_left rfl]
        dsimp at h_pole
        have h_adj : petersenThreePole.Adj u' v' := by
          dsimp [petersenThreePole]
          rw [SimpleGraph.fromRel_adj]
          refine ⟨?_, Or.inl h_pole⟩
          intro heq; subst heq; exact poleEdges_loopless u' h_pole
        exact h_adj
      · dsimp [macroExpansion_vertexEquiv]
        rw [hu_eq, hv_eq, hu_term, hv_unit]
        rw [columnEquiv_apply_T_inl a c r i hk (poleTerminal 0)]
        rw [columnEquiv_apply_T_inr a c r i hk]
        dsimp [petersenExpansionRel]
        have hrung_inc := ladderRungEdge_mem_incident (macroColumnCount a c r) (i, (0 : Fin 2))
        have hrung_edge : s((i, (0 : Fin 2)), (i, (1 : Fin 2))) ∈ (circularLadder (macroColumnCount a c r)).edgeFinset := by
          rw [SimpleGraph.incident, Finset.mem_filter] at hrung_inc
          exact hrung_inc.1
        refine ⟨hrung_edge, ?_⟩
        have hrung_eq := macroExpansion_incidentEdgeEquiv_apply_rung a c r h4 ⟨(i, 0), by rw [macroExpansionBaseSet_mem_iff]; exact Or.inl ⟨hk, rfl⟩⟩
        dsimp [poleTerminal]
        have h_inc : (incidentEdge (circularLadder (macroColumnCount a c r)) (i, 0) (i, 1) hrung_edge) =
                     ⟨ladderRungEdge (macroColumnCount a c r) (i, 0), ladderRungEdge_mem_incident (macroColumnCount a c r) (i, 0)⟩ := Subtype.ext rfl
        rw [h_inc, hrung_eq]; rfl
      · dsimp [macroExpansion_vertexEquiv]
        rw [hu_eq, hv_eq, hu_unit, hv_term]
        rw [columnEquiv_apply_T_inr a c r i hk]
        rw [columnEquiv_apply_T_inl a c r i hk (poleTerminal 0)]
        dsimp [petersenExpansionRel]
        have hrung_inc := ladderRungEdge_mem_incident (macroColumnCount a c r) (i, (0 : Fin 2))
        have hrung_edge : s((i, (0 : Fin 2)), (i, (1 : Fin 2))) ∈ (circularLadder (macroColumnCount a c r)).edgeFinset := by
          rw [SimpleGraph.incident, Finset.mem_filter] at hrung_inc
          exact hrung_inc.1
        have hrung_edge_rev : s((i, (1 : Fin 2)), (i, (0 : Fin 2))) ∈ (circularLadder (macroColumnCount a c r)).edgeFinset := by
          rwa [Sym2.eq_swap]
        refine ⟨hrung_edge_rev, ?_⟩
        have hrung_eq := macroExpansion_incidentEdgeEquiv_apply_rung a c r h4 ⟨(i, 0), by rw [macroExpansionBaseSet_mem_iff]; exact Or.inl ⟨hk, rfl⟩⟩
        dsimp [poleTerminal]
        have h_inc : (incidentEdge (circularLadder (macroColumnCount a c r)) (i, 0) (i, 1) hrung_edge) =
                     ⟨ladderRungEdge (macroColumnCount a c r) (i, 0), ladderRungEdge_mem_incident (macroColumnCount a c r) (i, 0)⟩ := Subtype.ext rfl
        rw [h_inc, hrung_eq]; rfl
    · -- B
      have hu_eq := eq_cast_symm_B (macroWord a c r i) hk u_col
      have hv_eq := eq_cast_symm_B (macroWord a c r i) hk v_col
      have hrel' : columnInternalRelRaw .B (hk ▸ u_col) (hk ▸ v_col) := by
        rw [← rel_cast_B (macroWord a c r i) hk u_col v_col]; exact hrel
      dsimp [columnInternalRelRaw, poleAndRungRel] at hrel'
      rcases hrel' with (h_pole | ⟨hu_term, hv_unit⟩ | ⟨hu_unit, hv_term⟩)
      · rcases h1 : (hk ▸ u_col) with u' | u' <;> rcases h2 : (hk ▸ v_col) with v' | v' <;>
          rw [h1, h2] at h_pole <;> try cases h_pole
        dsimp [macroExpansion_vertexEquiv]
        rw [hu_eq, hv_eq, h1, h2]
        rw [columnEquiv_apply_B_inl a c r i hk u']
        rw [columnEquiv_apply_B_inl a c r i hk v']
        dsimp [petersenExpansionRel]
        rw [ite_eq_left rfl]
        dsimp at h_pole
        have h_adj : petersenThreePole.Adj u' v' := by
          dsimp [petersenThreePole]
          rw [SimpleGraph.fromRel_adj]
          refine ⟨?_, Or.inl h_pole⟩
          intro heq; subst heq; exact poleEdges_loopless u' h_pole
        exact h_adj
      · dsimp [macroExpansion_vertexEquiv]
        rw [hu_eq, hv_eq, hu_term, hv_unit]
        rw [columnEquiv_apply_B_inl a c r i hk (poleTerminal 0)]
        rw [columnEquiv_apply_B_inr a c r i hk]
        dsimp [petersenExpansionRel]
        have hrung_inc := ladderRungEdge_mem_incident (macroColumnCount a c r) (i, (1 : Fin 2))
        have hrung_edge : s((i, (1 : Fin 2)), (i, (0 : Fin 2))) ∈ (circularLadder (macroColumnCount a c r)).edgeFinset := by
          rw [SimpleGraph.incident, Finset.mem_filter] at hrung_inc
          exact hrung_inc.1
        refine ⟨hrung_edge, ?_⟩
        have hrung_eq := macroExpansion_incidentEdgeEquiv_apply_rung a c r h4 ⟨(i, 1), by rw [macroExpansionBaseSet_mem_iff]; exact Or.inr ⟨hk, rfl⟩⟩
        dsimp [poleTerminal]
        have h_inc : (incidentEdge (circularLadder (macroColumnCount a c r)) (i, 1) (i, 0) hrung_edge) =
                     ⟨ladderRungEdge (macroColumnCount a c r) (i, 1), ladderRungEdge_mem_incident (macroColumnCount a c r) (i, 1)⟩ := Subtype.ext rfl
        rw [h_inc, hrung_eq]; rfl
      · dsimp [macroExpansion_vertexEquiv]
        rw [hu_eq, hv_eq, hu_unit, hv_term]
        rw [columnEquiv_apply_B_inr a c r i hk]
        rw [columnEquiv_apply_B_inl a c r i hk (poleTerminal 0)]
        dsimp [petersenExpansionRel]
        have hrung_inc := ladderRungEdge_mem_incident (macroColumnCount a c r) (i, (1 : Fin 2))
        have hrung_edge : s((i, (1 : Fin 2)), (i, (0 : Fin 2))) ∈ (circularLadder (macroColumnCount a c r)).edgeFinset := by
          rw [SimpleGraph.incident, Finset.mem_filter] at hrung_inc
          exact hrung_inc.1
        have hrung_edge_rev : s((i, (0 : Fin 2)), (i, (1 : Fin 2))) ∈ (circularLadder (macroColumnCount a c r)).edgeFinset := by
          rwa [Sym2.eq_swap]
        refine ⟨hrung_edge_rev, ?_⟩
        have hrung_eq := macroExpansion_incidentEdgeEquiv_apply_rung a c r h4 ⟨(i, 1), by rw [macroExpansionBaseSet_mem_iff]; exact Or.inr ⟨hk, rfl⟩⟩
        dsimp [poleTerminal]
        have h_inc : (incidentEdge (circularLadder (macroColumnCount a c r)) (i, 1) (i, 0) hrung_edge) =
                     ⟨ladderRungEdge (macroColumnCount a c r) (i, 1), ladderRungEdge_mem_incident (macroColumnCount a c r) (i, 1)⟩ := Subtype.ext rfl
        rw [h_inc, hrung_eq]; rfl
    · -- R
      have hu_eq := eq_cast_symm_R (macroWord a c r i) hk u_col
      have hv_eq := eq_cast_symm_R (macroWord a c r i) hk v_col
      have hrel' : columnInternalRelRaw .R (hk ▸ u_col) (hk ▸ v_col) := by
        rw [← rel_cast_R (macroWord a c r i) hk u_col v_col]; exact hrel
      dsimp [columnInternalRelRaw, plainRungRel] at hrel'
      rcases hrel' with (⟨hu0, hv1⟩ | ⟨hu1, hv0⟩)
      · dsimp [macroExpansion_vertexEquiv]
        rw [hu_eq, hv_eq, hu0, hv1]
        rw [columnEquiv_apply_R_0 a c r i hk]
        rw [columnEquiv_apply_R_1 a c r i hk]
        dsimp [petersenExpansionRel]
        have hrung_inc := ladderRungEdge_mem_incident (macroColumnCount a c r) (i, (0 : Fin 2))
        rw [SimpleGraph.incident, Finset.mem_filter] at hrung_inc
        have hmem := hrung_inc.1
        dsimp [ladderRungEdge] at hmem
        rw [SimpleGraph.mem_edgeFinset] at hmem
        exact hmem
      · dsimp [macroExpansion_vertexEquiv]
        rw [hu_eq, hv_eq, hu1, hv0]
        rw [columnEquiv_apply_R_1 a c r i hk]
        rw [columnEquiv_apply_R_0 a c r i hk]
        dsimp [petersenExpansionRel]
        have hrung_inc := ladderRungEdge_mem_incident (macroColumnCount a c r) (i, (1 : Fin 2))
        rw [SimpleGraph.incident, Finset.mem_filter] at hrung_inc
        have hmem := hrung_inc.1
        dsimp [ladderRungEdge] at hmem
        rw [SimpleGraph.mem_edgeFinset] at hmem
        exact hmem

lemma wordRungRel_subset_wordColumnInternalRel {n : Nat} (W : Fin n → ColumnKind)
    (u v : WordVertex W) : wordRungRel W u v → wordColumnInternalRel W u v := by
  rintro ⟨i, (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)⟩
  · refine ⟨i, ordinaryTop (W i), ordinaryBottom (W i), ?_, rfl, rfl⟩
    cases W i with
    | T => exact Or.inr (Or.inl ⟨rfl, rfl⟩)
    | B => exact Or.inr (Or.inr ⟨rfl, rfl⟩)
    | R => exact Or.inl ⟨rfl, rfl⟩
  · refine ⟨i, ordinaryBottom (W i), ordinaryTop (W i), ?_, rfl, rfl⟩
    cases W i with
    | T => exact Or.inr (Or.inr ⟨rfl, rfl⟩)
    | B => exact Or.inr (Or.inl ⟨rfl, rfl⟩)
    | R => exact Or.inr ⟨rfl, rfl⟩

lemma macroExpansion_rung_attachment (a c r : Nat)
    (hN : 0 < macroColumnCount a c r)
    (h4 : 4 ≤ macroColumnCount a c r)
    [NeZero (macroColumnCount a c r)]
    (u v : WordVertex (macroWord a c r)) :
    wordRungRel (macroWord a c r) u v →
      (petersenExpansion (circularLadder (macroColumnCount a c r))
        (macroExpansionBaseSet a c r)
        (fun z => macroExpansion_incidentEdgeEquiv a c r h4 z)).Adj
        (macroExpansion_vertexEquiv a c r hN u)
        (macroExpansion_vertexEquiv a c r hN v) := by
  intro h
  exact macroExpansion_internal_pole_adjacency a c r hN h4 u v
    (wordRungRel_subset_wordColumnInternalRel (macroWord a c r) u v h)

lemma ladderFwdEdge_mem_edgeFinset (N : Nat) [NeZero N] (h3 : 3 ≤ N) (i : Fin N) (s : Fin 2) :
    s((i, s), (finNextOf N i, s)) ∈ (circularLadder N).edgeFinset := by
  have hinc := ladderFwdEdge_mem_incident N h3 (i, s)
  rw [SimpleGraph.incident, Finset.mem_filter] at hinc
  exact hinc.1

lemma ladderFwdEdge_adj (N : Nat) [NeZero N] (h3 : 3 ≤ N) (i : Fin N) (s : Fin 2) :
    (circularLadder N).Adj (i, s) (finNextOf N i, s) := by
  have hmem := ladderFwdEdge_mem_edgeFinset N h3 i s
  rw [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet] at hmem
  exact hmem

lemma macroExpansionBaseSet_T_zero_mem (a c r : Nat) (i : Fin (macroColumnCount a c r))
    (h : macroWord a c r i = .T) :
    (i, (0:Fin 2)) ∈ macroExpansionBaseSet a c r := by
  rw [macroExpansionBaseSet_mem_iff]; exact Or.inl ⟨h, rfl⟩

lemma macroExpansionBaseSet_B_one_mem (a c r : Nat) (i : Fin (macroColumnCount a c r))
    (h : macroWord a c r i = .B) :
    (i, (1:Fin 2)) ∈ macroExpansionBaseSet a c r := by
  rw [macroExpansionBaseSet_mem_iff]; exact Or.inr ⟨h, rfl⟩

lemma macroExpansionBaseSet_not_T_one (a c r : Nat) (i : Fin (macroColumnCount a c r))
    (h : macroWord a c r i = .T) :
    (i, (1:Fin 2)) ∉ macroExpansionBaseSet a c r := by
  rw [macroExpansionBaseSet_mem_iff]
  rintro (⟨h1, heq⟩ | ⟨h1, _⟩)
  · simp at heq
  · rw [h] at h1; cases h1

lemma macroExpansionBaseSet_not_B_zero (a c r : Nat) (i : Fin (macroColumnCount a c r))
    (h : macroWord a c r i = .B) :
    (i, (0:Fin 2)) ∉ macroExpansionBaseSet a c r := by
  rw [macroExpansionBaseSet_mem_iff]
  rintro (⟨h1, _⟩ | ⟨h1, heq⟩)
  · rw [h] at h1; cases h1
  · simp at heq

lemma macroExpansionBaseSet_not_R_zero (a c r : Nat) (i : Fin (macroColumnCount a c r))
    (h : macroWord a c r i = .R) :
    (i, (0:Fin 2)) ∉ macroExpansionBaseSet a c r := by
  rw [macroExpansionBaseSet_mem_iff]
  rintro (⟨h1, _⟩ | ⟨h1, _⟩)
  · rw [h] at h1; cases h1
  · rw [h] at h1; cases h1

lemma macroExpansionBaseSet_not_R_one (a c r : Nat) (i : Fin (macroColumnCount a c r))
    (h : macroWord a c r i = .R) :
    (i, (1:Fin 2)) ∉ macroExpansionBaseSet a c r := by
  rw [macroExpansionBaseSet_mem_iff]
  rintro (⟨h1, _⟩ | ⟨h1, _⟩)
  · rw [h] at h1; cases h1
  · rw [h] at h1; cases h1

lemma macroExpansionRel_base_base (a c r : Nat) (h4 : 4 ≤ macroColumnCount a c r)
    [NeZero (macroColumnCount a c r)]
    (i : Fin (macroColumnCount a c r)) (s : Fin 2)
    (hb_i : (i, s) ∉ macroExpansionBaseSet a c r)
    (hb_j : (finNextOf (macroColumnCount a c r) i, s) ∉ macroExpansionBaseSet a c r)
    (hadj : (circularLadder (macroColumnCount a c r)).Adj (i, s)
      (finNextOf (macroColumnCount a c r) i, s)) :
    petersenExpansionRel (circularLadder (macroColumnCount a c r)) (macroExpansionBaseSet a c r)
      (fun z => macroExpansion_incidentEdgeEquiv a c r h4 z)
      (PetersenExpansionVertex.base ⟨(i, s), hb_i⟩)
      (PetersenExpansionVertex.base ⟨(finNextOf (macroColumnCount a c r) i, s), hb_j⟩) := by
  dsimp [petersenExpansionRel]
  exact hadj

lemma macroExpansionRel_pole_pole_zero (a c r : Nat) (h4 : 4 ≤ macroColumnCount a c r)
    [NeZero (macroColumnCount a c r)]
    (i : Fin (macroColumnCount a c r))
    (hne : i ≠ finNextOf (macroColumnCount a c r) i)
    (hb_i : (i, (0:Fin 2)) ∈ macroExpansionBaseSet a c r)
    (hb_j : (finNextOf (macroColumnCount a c r) i, (0:Fin 2)) ∈ macroExpansionBaseSet a c r) :
    petersenExpansionRel (circularLadder (macroColumnCount a c r)) (macroExpansionBaseSet a c r)
      (fun z => macroExpansion_incidentEdgeEquiv a c r h4 z)
      (PetersenExpansionVertex.pole ⟨(i, (0:Fin 2)), hb_i⟩ (poleTerminal 1))
      (PetersenExpansionVertex.pole ⟨(finNextOf (macroColumnCount a c r) i, (0:Fin 2)), hb_j⟩
        (poleTerminal 2)) := by
  have h3 : 3 ≤ macroColumnCount a c r := by omega
  have hmem := ladderFwdEdge_mem_edgeFinset (macroColumnCount a c r) h3 i (0:Fin 2)
  dsimp [petersenExpansionRel]
  split
  · rename_i heq
    exact (hne (congrArg Prod.fst (congrArg Subtype.val heq))).elim
  refine ⟨hmem, ?_, ?_⟩
  · rw [show incidentEdge (circularLadder (macroColumnCount a c r)) (i, (0:Fin 2))
          (finNextOf (macroColumnCount a c r) i, (0:Fin 2)) hmem
        = ⟨ladderFwdEdge (macroColumnCount a c r) (i, (0:Fin 2)),
           ladderFwdEdge_mem_incident (macroColumnCount a c r) h3 (i, (0:Fin 2))⟩ from
      Subtype.ext rfl,
    macroExpansion_incidentEdgeEquiv_apply_fwd]
    rw [ite_eq_left rfl]
  · rw [show ∀ hp : s((finNextOf (macroColumnCount a c r) i, (0:Fin 2)), (i, (0:Fin 2))) ∈
          (circularLadder (macroColumnCount a c r)).edgeFinset,
        incidentEdge (circularLadder (macroColumnCount a c r))
          (finNextOf (macroColumnCount a c r) i, (0:Fin 2)) (i, (0:Fin 2)) hp
        = ⟨ladderBwdEdge (macroColumnCount a c r) (finNextOf (macroColumnCount a c r) i, (0:Fin 2)),
           ladderBwdEdge_mem_incident (macroColumnCount a c r) h3
             (finNextOf (macroColumnCount a c r) i, (0:Fin 2))⟩ from
      fun hp => Subtype.ext (by
        dsimp only [incidentEdge, ladderBwdEdge]
        rw [Sym2.eq_iff]
        exact Or.inl ⟨rfl, by rw [finPrevOf_finNextOf]⟩),
    macroExpansion_incidentEdgeEquiv_apply_bwd]
    rw [ite_eq_left rfl]

lemma macroExpansionRel_pole_pole_one (a c r : Nat) (h4 : 4 ≤ macroColumnCount a c r)
    [NeZero (macroColumnCount a c r)]
    (i : Fin (macroColumnCount a c r))
    (hne : i ≠ finNextOf (macroColumnCount a c r) i)
    (hb_i : (i, (1:Fin 2)) ∈ macroExpansionBaseSet a c r)
    (hb_j : (finNextOf (macroColumnCount a c r) i, (1:Fin 2)) ∈ macroExpansionBaseSet a c r) :
    petersenExpansionRel (circularLadder (macroColumnCount a c r)) (macroExpansionBaseSet a c r)
      (fun z => macroExpansion_incidentEdgeEquiv a c r h4 z)
      (PetersenExpansionVertex.pole ⟨(i, (1:Fin 2)), hb_i⟩ (poleTerminal 2))
      (PetersenExpansionVertex.pole ⟨(finNextOf (macroColumnCount a c r) i, (1:Fin 2)), hb_j⟩
        (poleTerminal 1)) := by
  have h3 : 3 ≤ macroColumnCount a c r := by omega
  have hmem := ladderFwdEdge_mem_edgeFinset (macroColumnCount a c r) h3 i (1:Fin 2)
  dsimp [petersenExpansionRel]
  split
  · rename_i heq
    exact (hne (congrArg Prod.fst (congrArg Subtype.val heq))).elim
  refine ⟨hmem, ?_, ?_⟩
  · rw [show incidentEdge (circularLadder (macroColumnCount a c r)) (i, (1:Fin 2))
          (finNextOf (macroColumnCount a c r) i, (1:Fin 2)) hmem
        = ⟨ladderFwdEdge (macroColumnCount a c r) (i, (1:Fin 2)),
           ladderFwdEdge_mem_incident (macroColumnCount a c r) h3 (i, (1:Fin 2))⟩ from
      Subtype.ext rfl,
    macroExpansion_incidentEdgeEquiv_apply_fwd]
    rw [ite_eq_right (by simp)]
  · rw [show ∀ hp : s((finNextOf (macroColumnCount a c r) i, (1:Fin 2)), (i, (1:Fin 2))) ∈
          (circularLadder (macroColumnCount a c r)).edgeFinset,
        incidentEdge (circularLadder (macroColumnCount a c r))
          (finNextOf (macroColumnCount a c r) i, (1:Fin 2)) (i, (1:Fin 2)) hp
        = ⟨ladderBwdEdge (macroColumnCount a c r) (finNextOf (macroColumnCount a c r) i, (1:Fin 2)),
           ladderBwdEdge_mem_incident (macroColumnCount a c r) h3
             (finNextOf (macroColumnCount a c r) i, (1:Fin 2))⟩ from
      fun hp => Subtype.ext (by
        dsimp only [incidentEdge, ladderBwdEdge]
        rw [Sym2.eq_iff]
        exact Or.inl ⟨rfl, by rw [finPrevOf_finNextOf]⟩),
    macroExpansion_incidentEdgeEquiv_apply_bwd]
    rw [ite_eq_right (by simp)]

lemma macroExpansionRel_pole_base_zero (a c r : Nat) (h4 : 4 ≤ macroColumnCount a c r)
    [NeZero (macroColumnCount a c r)]
    (i : Fin (macroColumnCount a c r))
    (hb_i : (i, (0:Fin 2)) ∈ macroExpansionBaseSet a c r)
    (hb_j : (finNextOf (macroColumnCount a c r) i, (0:Fin 2)) ∉ macroExpansionBaseSet a c r) :
    petersenExpansionRel (circularLadder (macroColumnCount a c r)) (macroExpansionBaseSet a c r)
      (fun z => macroExpansion_incidentEdgeEquiv a c r h4 z)
      (PetersenExpansionVertex.pole ⟨(i, (0:Fin 2)), hb_i⟩ (poleTerminal 1))
      (PetersenExpansionVertex.base ⟨(finNextOf (macroColumnCount a c r) i, (0:Fin 2)), hb_j⟩) := by
  have h3 : 3 ≤ macroColumnCount a c r := by omega
  have hmem := ladderFwdEdge_mem_edgeFinset (macroColumnCount a c r) h3 i (0:Fin 2)
  dsimp [petersenExpansionRel]
  refine ⟨hmem, ?_⟩
  rw [show incidentEdge (circularLadder (macroColumnCount a c r)) (i, (0:Fin 2))
          (finNextOf (macroColumnCount a c r) i, (0:Fin 2)) hmem
        = ⟨ladderFwdEdge (macroColumnCount a c r) (i, (0:Fin 2)),
           ladderFwdEdge_mem_incident (macroColumnCount a c r) h3 (i, (0:Fin 2))⟩ from
    Subtype.ext rfl,
    macroExpansion_incidentEdgeEquiv_apply_fwd]
  rw [ite_eq_left rfl]

lemma macroExpansionRel_pole_base_one (a c r : Nat) (h4 : 4 ≤ macroColumnCount a c r)
    [NeZero (macroColumnCount a c r)]
    (i : Fin (macroColumnCount a c r))
    (hb_i : (i, (1:Fin 2)) ∈ macroExpansionBaseSet a c r)
    (hb_j : (finNextOf (macroColumnCount a c r) i, (1:Fin 2)) ∉ macroExpansionBaseSet a c r) :
    petersenExpansionRel (circularLadder (macroColumnCount a c r)) (macroExpansionBaseSet a c r)
      (fun z => macroExpansion_incidentEdgeEquiv a c r h4 z)
      (PetersenExpansionVertex.pole ⟨(i, (1:Fin 2)), hb_i⟩ (poleTerminal 2))
      (PetersenExpansionVertex.base ⟨(finNextOf (macroColumnCount a c r) i, (1:Fin 2)), hb_j⟩) := by
  have h3 : 3 ≤ macroColumnCount a c r := by omega
  have hmem := ladderFwdEdge_mem_edgeFinset (macroColumnCount a c r) h3 i (1:Fin 2)
  dsimp [petersenExpansionRel]
  refine ⟨hmem, ?_⟩
  rw [show incidentEdge (circularLadder (macroColumnCount a c r)) (i, (1:Fin 2))
          (finNextOf (macroColumnCount a c r) i, (1:Fin 2)) hmem
        = ⟨ladderFwdEdge (macroColumnCount a c r) (i, (1:Fin 2)),
           ladderFwdEdge_mem_incident (macroColumnCount a c r) h3 (i, (1:Fin 2))⟩ from
    Subtype.ext rfl,
    macroExpansion_incidentEdgeEquiv_apply_fwd]
  rw [ite_eq_right (by simp)]

lemma macroExpansionRel_base_pole_zero (a c r : Nat) (h4 : 4 ≤ macroColumnCount a c r)
    [NeZero (macroColumnCount a c r)]
    (i : Fin (macroColumnCount a c r))
    (hb_i : (i, (0:Fin 2)) ∉ macroExpansionBaseSet a c r)
    (hb_j : (finNextOf (macroColumnCount a c r) i, (0:Fin 2)) ∈ macroExpansionBaseSet a c r) :
    petersenExpansionRel (circularLadder (macroColumnCount a c r)) (macroExpansionBaseSet a c r)
      (fun z => macroExpansion_incidentEdgeEquiv a c r h4 z)
      (PetersenExpansionVertex.base ⟨(i, (0:Fin 2)), hb_i⟩)
      (PetersenExpansionVertex.pole ⟨(finNextOf (macroColumnCount a c r) i, (0:Fin 2)), hb_j⟩
        (poleTerminal 2)) := by
  have h3 : 3 ≤ macroColumnCount a c r := by omega
  have hmem := ladderFwdEdge_mem_edgeFinset (macroColumnCount a c r) h3 i (0:Fin 2)
  dsimp [petersenExpansionRel]
  refine ⟨hmem, ?_⟩
  rw [show ∀ hp : s((finNextOf (macroColumnCount a c r) i, (0:Fin 2)), (i, (0:Fin 2))) ∈
          (circularLadder (macroColumnCount a c r)).edgeFinset,
        incidentEdge (circularLadder (macroColumnCount a c r))
          (finNextOf (macroColumnCount a c r) i, (0:Fin 2)) (i, (0:Fin 2)) hp
        = ⟨ladderBwdEdge (macroColumnCount a c r) (finNextOf (macroColumnCount a c r) i, (0:Fin 2)),
           ladderBwdEdge_mem_incident (macroColumnCount a c r) h3
             (finNextOf (macroColumnCount a c r) i, (0:Fin 2))⟩ from
    fun hp => Subtype.ext (by
      dsimp only [incidentEdge, ladderBwdEdge]
      rw [Sym2.eq_iff]
      exact Or.inl ⟨rfl, by rw [finPrevOf_finNextOf]⟩),
    macroExpansion_incidentEdgeEquiv_apply_bwd]
  rw [ite_eq_left rfl]

lemma macroExpansionRel_base_pole_one (a c r : Nat) (h4 : 4 ≤ macroColumnCount a c r)
    [NeZero (macroColumnCount a c r)]
    (i : Fin (macroColumnCount a c r))
    (hb_i : (i, (1:Fin 2)) ∉ macroExpansionBaseSet a c r)
    (hb_j : (finNextOf (macroColumnCount a c r) i, (1:Fin 2)) ∈ macroExpansionBaseSet a c r) :
    petersenExpansionRel (circularLadder (macroColumnCount a c r)) (macroExpansionBaseSet a c r)
      (fun z => macroExpansion_incidentEdgeEquiv a c r h4 z)
      (PetersenExpansionVertex.base ⟨(i, (1:Fin 2)), hb_i⟩)
      (PetersenExpansionVertex.pole ⟨(finNextOf (macroColumnCount a c r) i, (1:Fin 2)), hb_j⟩
        (poleTerminal 1)) := by
  have h3 : 3 ≤ macroColumnCount a c r := by omega
  have hmem := ladderFwdEdge_mem_edgeFinset (macroColumnCount a c r) h3 i (1:Fin 2)
  dsimp [petersenExpansionRel]
  refine ⟨hmem, ?_⟩
  rw [show ∀ hp : s((finNextOf (macroColumnCount a c r) i, (1:Fin 2)), (i, (1:Fin 2))) ∈
          (circularLadder (macroColumnCount a c r)).edgeFinset,
        incidentEdge (circularLadder (macroColumnCount a c r))
          (finNextOf (macroColumnCount a c r) i, (1:Fin 2)) (i, (1:Fin 2)) hp
        = ⟨ladderBwdEdge (macroColumnCount a c r) (finNextOf (macroColumnCount a c r) i, (1:Fin 2)),
           ladderBwdEdge_mem_incident (macroColumnCount a c r) h3
             (finNextOf (macroColumnCount a c r) i, (1:Fin 2))⟩ from
    fun hp => Subtype.ext (by
      dsimp only [incidentEdge, ladderBwdEdge]
      rw [Sym2.eq_iff]
      exact Or.inl ⟨rfl, by rw [finPrevOf_finNextOf]⟩),
    macroExpansion_incidentEdgeEquiv_apply_bwd]
  rw [ite_eq_right (by simp)]


lemma macroExpansion_forward_rail_attachment (a c r : Nat)
    (hN : 0 < macroColumnCount a c r)
    (h4 : 4 ≤ macroColumnCount a c r)
    [NeZero (macroColumnCount a c r)]
    (i : Fin (macroColumnCount a c r)) (s : Fin 2) :
    (let u : WordVertex (macroWord a c r) :=
      ⟨i, forwardRail (macroWord a c r i) s⟩
     let j := finNextOf (macroColumnCount a c r) i
     let v : WordVertex (macroWord a c r) :=
       ⟨j, backwardRail (macroWord a c r j) s⟩
     (petersenExpansion (circularLadder (macroColumnCount a c r))
        (macroExpansionBaseSet a c r)
        (fun z => macroExpansion_incidentEdgeEquiv a c r h4 z)).Adj
        (macroExpansion_vertexEquiv a c r hN u)
        (macroExpansion_vertexEquiv a c r hN v)) := by
  dsimp only
  have h3 : 3 ≤ macroColumnCount a c r := by omega
  have hne : i ≠ finNextOf (macroColumnCount a c r) i := fun h =>
    finNextOf_ne_self _ (by omega) i h.symm
  dsimp [petersenExpansion]
  rw [SimpleGraph.fromRel_adj]
  refine ⟨?_, Or.inl ?_⟩
  · intro heq
    exact hne (congrArg Sigma.fst ((macroExpansion_vertexEquiv a c r hN).injective heq))
  · simp only [macroExpansion_vertexEquiv, Equiv.coe_fn_mk]
    match s with
    | 0 =>
      have hki3 : macroWord a c r i = .T ∨ macroWord a c r i = .B ∨ macroWord a c r i = .R := by
        cases macroWord a c r i <;> simp
      have hkj3 : macroWord a c r (finNextOf (macroColumnCount a c r) i) = .T ∨
                  macroWord a c r (finNextOf (macroColumnCount a c r) i) = .B ∨
                  macroWord a c r (finNextOf (macroColumnCount a c r) i) = .R := by
        cases macroWord a c r (finNextOf (macroColumnCount a c r) i) <;> simp
      rcases hki3 with hki | hki | hki <;> rcases hkj3 with hkj | hkj | hkj
      · rw [columnEquiv_forwardRail_T_zero a c r i hki,
            columnEquiv_backwardRail_T_zero a c r (finNextOf (macroColumnCount a c r) i) hkj]
        exact macroExpansionRel_pole_pole_zero a c r h4 i hne
          (macroExpansionBaseSet_T_zero_mem a c r i hki)
          (macroExpansionBaseSet_T_zero_mem a c r (finNextOf (macroColumnCount a c r) i) hkj)
      · rw [columnEquiv_forwardRail_T_zero a c r i hki,
            columnEquiv_backwardRail_B_zero a c r (finNextOf (macroColumnCount a c r) i) hkj]
        exact macroExpansionRel_pole_base_zero a c r h4 i
          (macroExpansionBaseSet_T_zero_mem a c r i hki)
          (macroExpansionBaseSet_not_B_zero a c r (finNextOf (macroColumnCount a c r) i) hkj)
      · rw [columnEquiv_forwardRail_T_zero a c r i hki,
            columnEquiv_backwardRail_R_zero a c r (finNextOf (macroColumnCount a c r) i) hkj]
        exact macroExpansionRel_pole_base_zero a c r h4 i
          (macroExpansionBaseSet_T_zero_mem a c r i hki)
          (macroExpansionBaseSet_not_R_zero a c r (finNextOf (macroColumnCount a c r) i) hkj)
      · rw [columnEquiv_forwardRail_B_zero a c r i hki,
            columnEquiv_backwardRail_T_zero a c r (finNextOf (macroColumnCount a c r) i) hkj]
        exact macroExpansionRel_base_pole_zero a c r h4 i
          (macroExpansionBaseSet_not_B_zero a c r i hki)
          (macroExpansionBaseSet_T_zero_mem a c r (finNextOf (macroColumnCount a c r) i) hkj)
      · rw [columnEquiv_forwardRail_B_zero a c r i hki,
            columnEquiv_backwardRail_B_zero a c r (finNextOf (macroColumnCount a c r) i) hkj]
        exact macroExpansionRel_base_base a c r h4 i (0:Fin 2)
          (macroExpansionBaseSet_not_B_zero a c r i hki)
          (macroExpansionBaseSet_not_B_zero a c r (finNextOf (macroColumnCount a c r) i) hkj)
          (ladderFwdEdge_adj (macroColumnCount a c r) h3 i (0:Fin 2))
      · rw [columnEquiv_forwardRail_B_zero a c r i hki,
            columnEquiv_backwardRail_R_zero a c r (finNextOf (macroColumnCount a c r) i) hkj]
        exact macroExpansionRel_base_base a c r h4 i (0:Fin 2)
          (macroExpansionBaseSet_not_B_zero a c r i hki)
          (macroExpansionBaseSet_not_R_zero a c r (finNextOf (macroColumnCount a c r) i) hkj)
          (ladderFwdEdge_adj (macroColumnCount a c r) h3 i (0:Fin 2))
      · rw [columnEquiv_forwardRail_R_zero a c r i hki,
            columnEquiv_backwardRail_T_zero a c r (finNextOf (macroColumnCount a c r) i) hkj]
        exact macroExpansionRel_base_pole_zero a c r h4 i
          (macroExpansionBaseSet_not_R_zero a c r i hki)
          (macroExpansionBaseSet_T_zero_mem a c r (finNextOf (macroColumnCount a c r) i) hkj)
      · rw [columnEquiv_forwardRail_R_zero a c r i hki,
            columnEquiv_backwardRail_B_zero a c r (finNextOf (macroColumnCount a c r) i) hkj]
        exact macroExpansionRel_base_base a c r h4 i (0:Fin 2)
          (macroExpansionBaseSet_not_R_zero a c r i hki)
          (macroExpansionBaseSet_not_B_zero a c r (finNextOf (macroColumnCount a c r) i) hkj)
          (ladderFwdEdge_adj (macroColumnCount a c r) h3 i (0:Fin 2))
      · rw [columnEquiv_forwardRail_R_zero a c r i hki,
            columnEquiv_backwardRail_R_zero a c r (finNextOf (macroColumnCount a c r) i) hkj]
        exact macroExpansionRel_base_base a c r h4 i (0:Fin 2)
          (macroExpansionBaseSet_not_R_zero a c r i hki)
          (macroExpansionBaseSet_not_R_zero a c r (finNextOf (macroColumnCount a c r) i) hkj)
          (ladderFwdEdge_adj (macroColumnCount a c r) h3 i (0:Fin 2))
    | 1 =>
      have hki3 : macroWord a c r i = .T ∨ macroWord a c r i = .B ∨ macroWord a c r i = .R := by
        cases macroWord a c r i <;> simp
      have hkj3 : macroWord a c r (finNextOf (macroColumnCount a c r) i) = .T ∨
                  macroWord a c r (finNextOf (macroColumnCount a c r) i) = .B ∨
                  macroWord a c r (finNextOf (macroColumnCount a c r) i) = .R := by
        cases macroWord a c r (finNextOf (macroColumnCount a c r) i) <;> simp
      rcases hki3 with hki | hki | hki <;> rcases hkj3 with hkj | hkj | hkj
      · rw [columnEquiv_forwardRail_T_one a c r i hki,
            columnEquiv_backwardRail_T_one a c r (finNextOf (macroColumnCount a c r) i) hkj]
        exact macroExpansionRel_base_base a c r h4 i (1:Fin 2)
          (macroExpansionBaseSet_not_T_one a c r i hki)
          (macroExpansionBaseSet_not_T_one a c r (finNextOf (macroColumnCount a c r) i) hkj)
          (ladderFwdEdge_adj (macroColumnCount a c r) h3 i (1:Fin 2))
      · rw [columnEquiv_forwardRail_T_one a c r i hki,
            columnEquiv_backwardRail_B_one a c r (finNextOf (macroColumnCount a c r) i) hkj]
        exact macroExpansionRel_base_pole_one a c r h4 i
          (macroExpansionBaseSet_not_T_one a c r i hki)
          (macroExpansionBaseSet_B_one_mem a c r (finNextOf (macroColumnCount a c r) i) hkj)
      · rw [columnEquiv_forwardRail_T_one a c r i hki,
            columnEquiv_backwardRail_R_one a c r (finNextOf (macroColumnCount a c r) i) hkj]
        exact macroExpansionRel_base_base a c r h4 i (1:Fin 2)
          (macroExpansionBaseSet_not_T_one a c r i hki)
          (macroExpansionBaseSet_not_R_one a c r (finNextOf (macroColumnCount a c r) i) hkj)
          (ladderFwdEdge_adj (macroColumnCount a c r) h3 i (1:Fin 2))
      · rw [columnEquiv_forwardRail_B_one a c r i hki,
            columnEquiv_backwardRail_T_one a c r (finNextOf (macroColumnCount a c r) i) hkj]
        exact macroExpansionRel_pole_base_one a c r h4 i
          (macroExpansionBaseSet_B_one_mem a c r i hki)
          (macroExpansionBaseSet_not_T_one a c r (finNextOf (macroColumnCount a c r) i) hkj)
      · rw [columnEquiv_forwardRail_B_one a c r i hki,
            columnEquiv_backwardRail_B_one a c r (finNextOf (macroColumnCount a c r) i) hkj]
        exact macroExpansionRel_pole_pole_one a c r h4 i hne
          (macroExpansionBaseSet_B_one_mem a c r i hki)
          (macroExpansionBaseSet_B_one_mem a c r (finNextOf (macroColumnCount a c r) i) hkj)
      · rw [columnEquiv_forwardRail_B_one a c r i hki,
            columnEquiv_backwardRail_R_one a c r (finNextOf (macroColumnCount a c r) i) hkj]
        exact macroExpansionRel_pole_base_one a c r h4 i
          (macroExpansionBaseSet_B_one_mem a c r i hki)
          (macroExpansionBaseSet_not_R_one a c r (finNextOf (macroColumnCount a c r) i) hkj)
      · rw [columnEquiv_forwardRail_R_one a c r i hki,
            columnEquiv_backwardRail_T_one a c r (finNextOf (macroColumnCount a c r) i) hkj]
        exact macroExpansionRel_base_base a c r h4 i (1:Fin 2)
          (macroExpansionBaseSet_not_R_one a c r i hki)
          (macroExpansionBaseSet_not_T_one a c r (finNextOf (macroColumnCount a c r) i) hkj)
          (ladderFwdEdge_adj (macroColumnCount a c r) h3 i (1:Fin 2))
      · rw [columnEquiv_forwardRail_R_one a c r i hki,
            columnEquiv_backwardRail_B_one a c r (finNextOf (macroColumnCount a c r) i) hkj]
        exact macroExpansionRel_base_pole_one a c r h4 i
          (macroExpansionBaseSet_not_R_one a c r i hki)
          (macroExpansionBaseSet_B_one_mem a c r (finNextOf (macroColumnCount a c r) i) hkj)
      · rw [columnEquiv_forwardRail_R_one a c r i hki,
            columnEquiv_backwardRail_R_one a c r (finNextOf (macroColumnCount a c r) i) hkj]
        exact macroExpansionRel_base_base a c r h4 i (1:Fin 2)
          (macroExpansionBaseSet_not_R_one a c r i hki)
          (macroExpansionBaseSet_not_R_one a c r (finNextOf (macroColumnCount a c r) i) hkj)
          (ladderFwdEdge_adj (macroColumnCount a c r) h3 i (1:Fin 2))
lemma macroExpansion_backward_rail_attachment (a c r : Nat)
    (hN : 0 < macroColumnCount a c r)
    (h4 : 4 ≤ macroColumnCount a c r)
    [NeZero (macroColumnCount a c r)]
    (i : Fin (macroColumnCount a c r)) (s : Fin 2) :
    (let u : WordVertex (macroWord a c r) :=
      ⟨finNextOf (macroColumnCount a c r) i,
        backwardRail (macroWord a c r (finNextOf (macroColumnCount a c r) i)) s⟩
     let v : WordVertex (macroWord a c r) :=
       ⟨i, forwardRail (macroWord a c r i) s⟩
     (petersenExpansion (circularLadder (macroColumnCount a c r))
        (macroExpansionBaseSet a c r)
        (fun z => macroExpansion_incidentEdgeEquiv a c r h4 z)).Adj
        (macroExpansion_vertexEquiv a c r hN u)
        (macroExpansion_vertexEquiv a c r hN v)) := by
  have := macroExpansion_forward_rail_attachment a c r hN h4 i s
  exact this.symm

lemma macroExpansion_retained_ladder_adjacency (a c r : Nat)
    (hN : 0 < macroColumnCount a c r)
    (h4 : 4 ≤ macroColumnCount a c r)
    [NeZero (macroColumnCount a c r)]
    (u v : WordVertex (macroWord a c r)) :
    wordRailRel (macroWord a c r) u v →
      (petersenExpansion (circularLadder (macroColumnCount a c r))
        (macroExpansionBaseSet a c r)
        (fun z => macroExpansion_incidentEdgeEquiv a c r h4 z)).Adj
        (macroExpansion_vertexEquiv a c r hN u)
        (macroExpansion_vertexEquiv a c r hN v) := by
  rintro ⟨i, s, (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)⟩
  · exact macroExpansion_forward_rail_attachment a c r hN h4 i s
  · exact macroExpansion_backward_rail_attachment a c r hN h4 i s

lemma macroExpansion_circularLadder_edgeBoundaryAtLeast
    (a c r : Nat) (_hN : 0 < macroColumnCount a c r)
    [NeZero (macroColumnCount a c r)]
    (h4 : 4 ≤ macroColumnCount a c r) :
    EdgeBoundaryAtLeast (circularLadder (macroColumnCount a c r)) 3 := by
  let N := macroColumnCount a c r
  have h3 : 3 ≤ N := by omega
  intro X hX hcompl
  let X0 : Finset (Fin N) := (X.filter (fun v => v.2 = 0)).image Prod.fst
  let X1 : Finset (Fin N) := (X.filter (fun v => v.2 = 1)).image Prod.fst
  have hX0_mem : ∀ i : Fin N, i ∈ X0 ↔ (i, (0 : Fin 2)) ∈ X := by
    intro i
    simp only [X0, Finset.mem_image, Finset.mem_filter]
    constructor
    · rintro ⟨⟨j, r⟩, ⟨hj_in, rfl⟩, rfl⟩
      exact hj_in
    · intro hi
      exact ⟨(i, 0), ⟨hi, rfl⟩, rfl⟩
  have hX1_mem : ∀ i : Fin N, i ∈ X1 ↔ (i, (1 : Fin 2)) ∈ X := by
    intro i
    simp only [X1, Finset.mem_image, Finset.mem_filter]
    constructor
    · rintro ⟨⟨j, r⟩, ⟨hj_in, rfl⟩, rfl⟩
      exact hj_in
    · intro hi
      exact ⟨(i, 1), ⟨hi, rfl⟩, rfl⟩
  -- Rung boundary edges
  have hrung_edge : ∀ i, ladderRungEdge N (i, 0) ∈ (circularLadder N).edgeFinset := by
    intro i
    have hinc := ladderRungEdge_mem_incident N (i, 0)
    rw [SimpleGraph.incident, Finset.mem_filter] at hinc
    exact hinc.1
  let rungCut : Finset (Sym2 (Fin N × Fin 2)) :=
    ((X0 \ X1) ∪ (X1 \ X0)).image (fun i => ladderRungEdge N (i, 0))
  have hrung_sub : rungCut ⊆ SimpleGraph.edgeBoundary (circularLadder N) X := by
    intro e he
    simp only [rungCut, Finset.mem_image, Finset.mem_union, Finset.mem_sdiff] at he
    rcases he with ⟨i, (⟨hi0, hi1⟩ | ⟨hi1, hi0⟩), rfl⟩
    · rw [hX0_mem] at hi0
      rw [hX1_mem] at hi1
      rw [SimpleGraph.edgeBoundary, Finset.mem_filter]
      refine ⟨hrung_edge i, ⟨(i, 0), hi0, (i, 1), hi1, rfl⟩⟩
    · rw [hX0_mem] at hi0
      rw [hX1_mem] at hi1
      rw [SimpleGraph.edgeBoundary, Finset.mem_filter]
      refine ⟨hrung_edge i, ⟨(i, 1), hi1, (i, 0), hi0, Sym2.eq_swap⟩⟩
  have hrung_card : rungCut.card = (X0 \ X1).card + (X1 \ X0).card := by
    rw [Finset.card_image_of_injective]
    · have hdisj : Disjoint (X0 \ X1) (X1 \ X0) := by
        rw [Finset.disjoint_left]
        intro x hx1 hx2
        simp only [Finset.mem_sdiff] at hx1 hx2
        exact hx1.2 hx2.1
      rw [Finset.card_union_of_disjoint hdisj]
    · intro i j heq
      dsimp [ladderRungEdge] at heq
      rw [Sym2.eq_iff] at heq
      rcases heq with ⟨h1, _⟩ | ⟨h1, _⟩
      · exact congrArg Prod.fst h1
      · have h01 : (0 : Fin 2) ≠ 1 := by decide
        have := congrArg Prod.snd h1
        exact (h01 this).elim
  -- Rail 0 boundary edges
  let rail0Cut : Finset (Sym2 (Fin N × Fin 2)) :=
    (SimpleGraph.edgeBoundary (SimpleGraph.cycleGraph N) X0).image (fun e => e.map (fun i => (i, (0 : Fin 2))))
  have hrail0_sub : rail0Cut ⊆ SimpleGraph.edgeBoundary (circularLadder N) X := by
    intro e he
    simp only [rail0Cut, Finset.mem_image] at he
    rcases he with ⟨e_cyc, he_bnd, rfl⟩
    simp only [SimpleGraph.edgeBoundary, Finset.mem_filter] at he_bnd ⊢
    rcases he_bnd with ⟨he_cyc, u, hu, w, hw, rfl⟩
    dsimp
    refine ⟨?_, ?_⟩
    · rw [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet]
      dsimp [circularLadder]
      rw [SimpleGraph.boxProd_adj]
      left
      rw [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet] at he_cyc
      exact ⟨he_cyc, rfl⟩
    · rw [hX0_mem] at hu hw
      exact ⟨(u, 0), hu, (w, 0), hw, rfl⟩
  have hrail0_card : rail0Cut.card = (SimpleGraph.edgeBoundary (SimpleGraph.cycleGraph N) X0).card := by
    apply Finset.card_image_of_injective
    intro e1 e2 heq
    induction e1 using Sym2.ind with
    | h a b =>
      induction e2 using Sym2.ind with
      | h c d =>
        dsimp at heq
        rw [Sym2.eq_iff] at heq ⊢
        rcases heq with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact Or.inl ⟨congrArg Prod.fst h1, congrArg Prod.fst h2⟩
        · exact Or.inr ⟨congrArg Prod.fst h1, congrArg Prod.fst h2⟩
  -- Rail 1 boundary edges
  let rail1Cut : Finset (Sym2 (Fin N × Fin 2)) :=
    (SimpleGraph.edgeBoundary (SimpleGraph.cycleGraph N) X1).image (fun e => e.map (fun i => (i, (1 : Fin 2))))
  have hrail1_sub : rail1Cut ⊆ SimpleGraph.edgeBoundary (circularLadder N) X := by
    intro e he
    simp only [rail1Cut, Finset.mem_image] at he
    rcases he with ⟨e_cyc, he_bnd, rfl⟩
    simp only [SimpleGraph.edgeBoundary, Finset.mem_filter] at he_bnd ⊢
    rcases he_bnd with ⟨he_cyc, u, hu, w, hw, rfl⟩
    dsimp
    refine ⟨?_, ?_⟩
    · rw [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet]
      dsimp [circularLadder]
      rw [SimpleGraph.boxProd_adj]
      left
      rw [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet] at he_cyc
      exact ⟨he_cyc, rfl⟩
    · rw [hX1_mem] at hu hw
      exact ⟨(u, 1), hu, (w, 1), hw, rfl⟩
  have hrail1_card : rail1Cut.card = (SimpleGraph.edgeBoundary (SimpleGraph.cycleGraph N) X1).card := by
    apply Finset.card_image_of_injective
    intro e1 e2 heq
    induction e1 using Sym2.ind with
    | h a b =>
      induction e2 using Sym2.ind with
      | h c d =>
        dsimp at heq
        rw [Sym2.eq_iff] at heq ⊢
        rcases heq with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact Or.inl ⟨congrArg Prod.fst h1, congrArg Prod.fst h2⟩
        · exact Or.inr ⟨congrArg Prod.fst h1, congrArg Prod.fst h2⟩
  -- Disjointness of the three cuts
  have hdisj_rung_rail0 : Disjoint rungCut rail0Cut := by
    rw [Finset.disjoint_left]
    rintro e he_rung he_rail0
    simp only [rungCut, Finset.mem_image, Finset.mem_union, Finset.mem_sdiff] at he_rung
    simp only [rail0Cut, Finset.mem_image] at he_rail0
    rcases he_rung with ⟨i, _, rfl⟩
    rcases he_rail0 with ⟨e_cyc, _, he_eq⟩
    induction e_cyc using Sym2.ind with
    | h a b =>
      dsimp [ladderRungEdge] at he_eq
      rw [Sym2.eq_iff] at he_eq
      rcases he_eq with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · have : (0 : Fin 2) = 1 := by have := congrArg Prod.snd h2; simp at this
        revert this; decide
      · have : (0 : Fin 2) = 1 := by have := congrArg Prod.snd h1; simp at this
        revert this; decide
  have hdisj_rung_rail1 : Disjoint rungCut rail1Cut := by
    rw [Finset.disjoint_left]
    rintro e he_rung he_rail1
    simp only [rungCut, Finset.mem_image, Finset.mem_union, Finset.mem_sdiff] at he_rung
    simp only [rail1Cut, Finset.mem_image] at he_rail1
    rcases he_rung with ⟨i, _, rfl⟩
    rcases he_rail1 with ⟨e_cyc, _, he_eq⟩
    induction e_cyc using Sym2.ind with
    | h a b =>
      dsimp [ladderRungEdge] at he_eq
      rw [Sym2.eq_iff] at he_eq
      rcases he_eq with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · have : (1 : Fin 2) = 0 := by have := congrArg Prod.snd h1; simp at this
        revert this; decide
      · have : (1 : Fin 2) = 0 := by have := congrArg Prod.snd h2; simp at this
        revert this; decide
  have hdisj_rail0_rail1 : Disjoint rail0Cut rail1Cut := by
    rw [Finset.disjoint_left]
    rintro e he_rail0 he_rail1
    simp only [rail0Cut, Finset.mem_image] at he_rail0
    simp only [rail1Cut, Finset.mem_image] at he_rail1
    rcases he_rail0 with ⟨e0, _, rfl⟩
    rcases he_rail1 with ⟨e1, _, he_eq⟩
    induction e0 using Sym2.ind with
    | h a b =>
      induction e1 using Sym2.ind with
      | h c d =>
        dsimp at he_eq
        rw [Sym2.eq_iff] at he_eq
        rcases he_eq with ⟨h1, _⟩ | ⟨h1, _⟩
        · have : (0 : Fin 2) = 1 := by have := congrArg Prod.snd h1; simp at this
          revert this; decide
        · have : (0 : Fin 2) = 1 := by have := congrArg Prod.snd h1; simp at this
          revert this; decide
  have htotal_sub : rungCut ∪ rail0Cut ∪ rail1Cut ⊆ SimpleGraph.edgeBoundary (circularLadder N) X := by
    rw [Finset.union_subset_iff, Finset.union_subset_iff]
    exact ⟨⟨hrung_sub, hrail0_sub⟩, hrail1_sub⟩
  have htotal_card : (rungCut ∪ rail0Cut ∪ rail1Cut).card =
      (X0 \ X1).card + (X1 \ X0).card +
      (SimpleGraph.edgeBoundary (SimpleGraph.cycleGraph N) X0).card +
      (SimpleGraph.edgeBoundary (SimpleGraph.cycleGraph N) X1).card := by
    rw [Finset.card_union_of_disjoint, Finset.card_union_of_disjoint]
    · rw [hrung_card, hrail0_card, hrail1_card]
    · exact hdisj_rung_rail0
    · rw [Finset.disjoint_union_left]
      exact ⟨hdisj_rung_rail1, hdisj_rail0_rail1⟩
  have h_bound : (X0 \ X1).card + (X1 \ X0).card +
      (SimpleGraph.edgeBoundary (SimpleGraph.cycleGraph N) X0).card +
      (SimpleGraph.edgeBoundary (SimpleGraph.cycleGraph N) X1).card ≤
      (SimpleGraph.edgeBoundary (circularLadder N) X).card := by
    rw [← htotal_card]
    exact Finset.card_le_card htotal_sub
  change 3 ≤ (SimpleGraph.edgeBoundary (circularLadder N) X).card
  -- Case analysis on X0, X1
  by_cases h0_ne : X0.Nonempty ∧ (Finset.univ \ X0).Nonempty
  · have hbnd0 : 2 ≤ (SimpleGraph.edgeBoundary (SimpleGraph.cycleGraph N) X0).card :=
      cycleGraph_boundary_card_ge_two N h3 X0 h0_ne.1 h0_ne.2
    by_cases h1_ne : X1.Nonempty ∧ (Finset.univ \ X1).Nonempty
    · have hbnd1 : 2 ≤ (SimpleGraph.edgeBoundary (SimpleGraph.cycleGraph N) X1).card :=
        cycleGraph_boundary_card_ge_two N h3 X1 h1_ne.1 h1_ne.2
      omega
    · push Not at h1_ne
      by_cases h1_emp : X1 = ∅
      · have hdiff : (X0 \ X1).Nonempty := by
          rw [h1_emp, Finset.sdiff_empty]
          exact h0_ne.1
        have hcard : 1 ≤ (X0 \ X1).card := Finset.Nonempty.card_pos hdiff
        omega
      · have h_not_compl := h1_ne (Finset.nonempty_iff_ne_empty.mpr h1_emp)
        rw [Finset.sdiff_eq_empty_iff_subset] at h_not_compl
        have h1_univ : X1 = Finset.univ := by
          rw [← Finset.univ_subset_iff]
          exact h_not_compl
        have hdiff : (X1 \ X0).Nonempty := by
          rw [h1_univ]
          exact h0_ne.2
        have hcard : 1 ≤ (X1 \ X0).card := Finset.Nonempty.card_pos hdiff
        omega
  · push Not at h0_ne
    by_cases h0_emp : X0 = ∅
    · have h1_ne : X1.Nonempty := by
        rcases hX with ⟨⟨i, r⟩, hin⟩
        fin_cases r
        · exfalso
          have : i ∈ X0 := (hX0_mem i).mpr hin
          rw [h0_emp] at this; cases this
        · exact ⟨i, (hX1_mem i).mpr hin⟩
      by_cases h1_univ : X1 = Finset.univ
      · have hdiff : X1 \ X0 = Finset.univ := by rw [h1_univ, h0_emp, Finset.sdiff_empty]
        have hcard : (X1 \ X0).card = N := by rw [hdiff, Finset.card_univ, Fintype.card_fin]
        omega
      · have h1_compl : (Finset.univ \ X1).Nonempty := by
          rw [Finset.nonempty_iff_ne_empty]
          intro hemp
          rw [Finset.sdiff_eq_empty_iff_subset] at hemp
          have := Finset.univ_subset_iff.mp hemp
          contradiction
        have hbnd1 : 2 ≤ (SimpleGraph.edgeBoundary (SimpleGraph.cycleGraph N) X1).card :=
          cycleGraph_boundary_card_ge_two N h3 X1 h1_ne h1_compl
        have hdiff : (X1 \ X0).Nonempty := by rwa [h0_emp, Finset.sdiff_empty]
        have hcard : 1 ≤ (X1 \ X0).card := Finset.Nonempty.card_pos hdiff
        omega
    · have h_not_compl := h0_ne (Finset.nonempty_iff_ne_empty.mpr h0_emp)
      rw [Finset.sdiff_eq_empty_iff_subset] at h_not_compl
      have h0_univ : X0 = Finset.univ := by
        rw [← Finset.univ_subset_iff]
        exact h_not_compl
      have h1_not_univ : X1 ≠ Finset.univ := by
        intro h1_u
        rcases hcompl with ⟨⟨i, r⟩, hout⟩
        rw [Finset.mem_sdiff] at hout
        have hout_not := hout.2
        fin_cases r
        · have : i ∈ X0 := by rw [h0_univ]; exact Finset.mem_univ _
          rw [hX0_mem] at this; exact hout_not this
        · have : i ∈ X1 := by rw [h1_u]; exact Finset.mem_univ _
          rw [hX1_mem] at this; exact hout_not this
      by_cases h1_emp : X1 = ∅
      · have hdiff : X0 \ X1 = Finset.univ := by rw [h0_univ, h1_emp, Finset.sdiff_empty]
        have hcard : (X0 \ X1).card = N := by rw [hdiff, Finset.card_univ, Fintype.card_fin]
        omega
      · have h1_ne : X1.Nonempty := Finset.nonempty_iff_ne_empty.mpr h1_emp
        have h1_compl : (Finset.univ \ X1).Nonempty := by
          rw [Finset.nonempty_iff_ne_empty]
          intro hemp
          rw [Finset.sdiff_eq_empty_iff_subset] at hemp
          have := Finset.univ_subset_iff.mp hemp
          contradiction
        have hbnd1 : 2 ≤ (SimpleGraph.edgeBoundary (SimpleGraph.cycleGraph N) X1).card :=
          cycleGraph_boundary_card_ge_two N h3 X1 h1_ne h1_compl
        have hdiff : (X0 \ X1).Nonempty := by
          rw [h0_univ]
          exact h1_compl
        have hcard : 1 ≤ (X0 \ X1).card := Finset.Nonempty.card_pos hdiff
        omega

/- A bijective vertex map preserving adjacency between finite cubic graphs
automatically reflects adjacency: on each vertex it injects a three-element
neighbor set into another three-element neighbor set. -/
noncomputable def graphIsoOfEquivOfCubicOfMapAdj
    {V W : Type*} [Fintype V] [DecidableEq V]
    [Fintype W] [DecidableEq W]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (G' : SimpleGraph W) [DecidableRel G'.Adj]
    (e : V ≃ W) (hG : IsCubic G) (hG' : IsCubic G')
    (hmap : ∀ {u v : V}, G.Adj u v → G'.Adj (e u) (e v)) :
    G ≃g G' where
  toEquiv := e
  map_rel_iff' := by
    intro u v
    constructor
    · intro huv
      let f : G.neighborFinset u → G'.neighborFinset (e u) := fun w =>
        ⟨e w.1, (SimpleGraph.mem_neighborFinset (G := G') (v := e u) (e w.1)).mpr
          (hmap ((SimpleGraph.mem_neighborFinset (G := G) (v := u) w.1).mp w.2))⟩
      have hf : Function.Injective f := by
        intro x y hxy
        apply Subtype.ext
        apply e.injective
        exact congrArg Subtype.val hxy
      have hcardG : Fintype.card (G.neighborFinset u) = 3 := by
        rw [Fintype.card_coe, ← incident_card_eq_neighborFinset]
        exact hG u
      have hcardG' : Fintype.card (G'.neighborFinset (e u)) = 3 := by
        rw [Fintype.card_coe, ← incident_card_eq_neighborFinset]
        exact hG' (e u)
      have hbij : Function.Bijective f :=
        (Fintype.bijective_iff_injective_and_card f).2
          ⟨hf, hcardG.trans hcardG'.symm⟩
      let ev : G'.neighborFinset (e u) :=
        ⟨e v, (SimpleGraph.mem_neighborFinset (G := G') (v := e u) (e v)).mpr huv⟩
      obtain ⟨w, hw⟩ := hbij.2 ev
      have hwv : w.1 = v := by
        apply e.injective
        exact congrArg Subtype.val hw
      simpa [hwv] using
        (SimpleGraph.mem_neighborFinset (G := G) (v := u) w.1).mp w.2
    · exact hmap

noncomputable def macroWordGraph_iso_petersenExpansion
    (a c r : Nat) (hN : 0 < macroColumnCount a c r)
    (h4 : 4 ≤ macroColumnCount a c r)
    [NeZero (macroColumnCount a c r)] :
    macroWordGraph a c r hN ≃g
      petersenExpansion (circularLadder (macroColumnCount a c r))
        (macroExpansionBaseSet a c r)
        (fun v => macroExpansion_incidentEdgeEquiv a c r h4 v) := by
  let e := macroExpansion_vertexEquiv a c r hN
  apply graphIsoOfEquivOfCubicOfMapAdj
    (macroWordGraph a c r hN)
    (petersenExpansion (circularLadder (macroColumnCount a c r))
      (macroExpansionBaseSet a c r)
      (fun v => macroExpansion_incidentEdgeEquiv a c r h4 v)) e
    (macroWordGraph_cubic a c r hN h4)
    (petersenExpansion_cubic (circularLadder (macroColumnCount a c r))
      (circularLadder_cubic (macroColumnCount a c r) h4)
      (macroExpansionBaseSet a c r)
      (fun v => macroExpansion_incidentEdgeEquiv a c r h4 v))
  intro u v huv
  dsimp [macroWordGraph] at huv
  change (SimpleGraph.fromRel
    (fun x y => wordColumnInternalRel (macroWord a c r) x y ∨
      wordRailRel (macroWord a c r) x y)).Adj u v at huv
  rw [SimpleGraph.fromRel_adj] at huv
  rcases huv.2 with hrel | hrel
  · rcases hrel with hinter | hrail
    · exact macroExpansion_internal_pole_adjacency a c r hN h4 u v hinter
    · exact macroExpansion_retained_ladder_adjacency a c r hN h4 u v hrail
  · rcases hrel with hinter | hrail
    · exact (macroExpansion_internal_pole_adjacency a c r hN h4 v u hinter).symm
    · exact (macroExpansion_retained_ladder_adjacency a c r hN h4 v u hrail).symm

/-- Lower-bound half of the macro-word cyclic-connectivity proof. -/
theorem macroWordGraph_cyclicallyAtLeastThree (a c r : Nat) (ha : 0 < a) (hr : 0 < r)
    (hN : 0 < macroColumnCount a c r) (h4 : 4 ≤ macroColumnCount a c r) :
    SimpleGraph.CyclicallyAtLeast (macroWordGraph a c r hN) 3 := by
  let : NeZero (macroColumnCount a c r) := ⟨Nat.ne_of_gt hN⟩
  have hexact := petersenExpansion_cc3_exact
    (circularLadder (macroColumnCount a c r))
    (circularLadder_cubic (macroColumnCount a c r) h4)
    (macroExpansion_circularLadder_edgeBoundaryAtLeast a c r hN h4)
    (macroExpansionBaseSet a c r)
    (fun v => macroExpansion_incidentEdgeEquiv a c r h4 v)
    ((Finset.card_pos).mpr (macroExpansionBaseSet_nonempty a c r ha hr hN))
  have htransport := cyclicallyExactlyThree_of_iso
    (macroWordGraph_iso_petersenExpansion a c r hN h4).symm hexact
  exact htransport.1

/-- Explicit three-cut half of the macro-word connectivity proof. -/
theorem macroWordGraph_hasCyclicThreeCut (a c r : Nat) (ha : 0 < a) (hr : 0 < r)
    (hN : 0 < macroColumnCount a c r) (h4 : 4 ≤ macroColumnCount a c r) :
    ∃ X : Finset (WordVertex (macroWord a c r)),
      SimpleGraph.IsCyclicCut (macroWordGraph a c r hN) X ∧
        (SimpleGraph.edgeBoundary (macroWordGraph a c r hN) X).card = 3 := by
  let : NeZero (macroColumnCount a c r) := ⟨Nat.ne_of_gt hN⟩
  have hexact := petersenExpansion_cc3_exact
    (circularLadder (macroColumnCount a c r))
    (circularLadder_cubic (macroColumnCount a c r) h4)
    (macroExpansion_circularLadder_edgeBoundaryAtLeast a c r hN h4)
    (macroExpansionBaseSet a c r)
    (fun v => macroExpansion_incidentEdgeEquiv a c r h4 v)
    ((Finset.card_pos).mpr (macroExpansionBaseSet_nonempty a c r ha hr hN))
  have htransport := cyclicallyExactlyThree_of_iso
    (macroWordGraph_iso_petersenExpansion a c r hN h4).symm hexact
  obtain ⟨X, hcut, hcard⟩ := htransport.2
  exact ⟨X, hcut, hcard⟩

theorem macroWordGraph_cyclicallyExactlyThree (a c r : Nat) (ha : 0 < a) (hr : 0 < r)
    (hN : 0 < macroColumnCount a c r) (h4 : 4 ≤ macroColumnCount a c r) :
    CyclicallyExactlyThree (macroWordGraph a c r hN) := by
  obtain ⟨X, hcut, hcard⟩ := macroWordGraph_hasCyclicThreeCut a c r ha hr hN h4
  exact cyclicallyExactly_of_lower_of_witness (macroWordGraph a c r hN) 3
    (macroWordGraph_cyclicallyAtLeastThree a c r ha hr hN h4) X hcut hcard


end SnarkBounds
