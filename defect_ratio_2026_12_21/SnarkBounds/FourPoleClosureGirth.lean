module

public import SnarkBounds.FourPoleEdgePair
public import Cubic.Connectivity

@[expose] public section


namespace SnarkBounds
open SimpleGraph Finset
universe u v

/-- Local-cycle half of the distance-controlled closure lemma.  When the
visited-block set has cardinality at most one, the cycle lies in one
admissible pole and is bounded by that pole's girth field. -/
lemma finNext_ne_self_of_two_le {n : Nat} [NeZero n] (hn2 : 2 <= n) (k : Fin n) :
    finNext n k ≠ k := by
  intro h
  have hv := congrArg Fin.val h
  dsimp [finNext] at hv
  by_cases h1 : k.val + 1 = n
  · rw [h1, Nat.mod_self] at hv
    omega
  · rw [Nat.mod_eq_of_lt (by omega : k.val + 1 < n)] at hv
    omega

def myFinPrev (n : Nat) [NeZero n] (i : Fin n) : Fin n :=
  ⟨(i.val + n - 1) % n, Nat.mod_lt _ (NeZero.pos n)⟩

lemma finNext_myFinPrev (n : Nat) [NeZero n] (i : Fin n) :
    finNext n (myFinPrev n i) = i := by
  ext
  dsimp [finNext, myFinPrev]
  have hn : 0 < n := NeZero.pos n
  have hi := i.isLt
  by_cases h : i.val = 0
  · rw [h]
    have : (0 + n - 1) % n = n - 1 := by
      rw [zero_add, Nat.mod_eq_of_lt (by omega)]
    rw [this]
    have : n - 1 + 1 = n := by omega
    rw [this, Nat.mod_self]
  · have : (i.val + n - 1) % n = i.val - 1 := by
      have : i.val + n - 1 = (i.val - 1) + n := by omega
      rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    rw [this]
    have : i.val - 1 + 1 = i.val := by omega
    rw [this, Nat.mod_eq_of_lt hi]

lemma myFinPrev_finNext (n : Nat) [NeZero n] (i : Fin n) :
    myFinPrev n (finNext n i) = i := by
  ext
  dsimp [finNext, myFinPrev]
  have hn : 0 < n := NeZero.pos n
  have hi := i.isLt
  by_cases h : i.val + 1 = n
  · rw [h, Nat.mod_self]
    have : (0 + n - 1) % n = n - 1 := by
      rw [zero_add, Nat.mod_eq_of_lt (by omega)]
    rw [this]
    omega
  · have : (i.val + 1) % n = i.val + 1 := Nat.mod_eq_of_lt (by omega)
    rw [this]
    have : (i.val + 1 + n - 1) % n = i.val := by
      have : i.val + 1 + n - 1 = i.val + n := by omega
      rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt hi]
    rw [this]

lemma fourPole_edge_cases {Letter : Type v} (Q : Letter -> FourPole)
    {n : Nat} [NeZero n] (W : Fin n -> Letter) (hn2 : 2 <= n)
    {u v : FourPoleWordVertex Q W}
    (hadj : (fourPoleCircularGraph Q W).Adj u v) :
    s(u, v) ∈ fourPoleJunctionEdges Q W ∨ u.1 = v.1 := by
  have hedge : s(u, v) ∈ (fourPoleCircularGraph Q W).edgeFinset := by
    rw [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet]; exact hadj
  rw [fourPole_edgeFinset_eq_biUnion_chargedEdges Q W hn2] at hedge
  simp only [fourPoleChargedEdges, Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_union] at hedge
  rcases hedge with ⟨i, hint | hjunc⟩
  · right
    simp only [fourPoleInternalEdges, Finset.mem_image] at hint
    obtain ⟨e0, _, he_eq⟩ := hint
    induction e0 using Sym2.ind with
    | _ a b =>
      rw [Sym2.map_mk, Sym2.eq_iff] at he_eq
      rcases he_eq with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · have hu : u.1 = i := (congrArg (fun z : FourPoleWordVertex Q W => z.1) h1).symm
        have hv : v.1 = i := (congrArg (fun z : FourPoleWordVertex Q W => z.1) h2).symm
        rw [hu, hv]
      · have hv : v.1 = i := (congrArg (fun z : FourPoleWordVertex Q W => z.1) h1).symm
        have hu : u.1 = i := (congrArg (fun z : FourPoleWordVertex Q W => z.1) h2).symm
        rw [hu, hv]
  · left
    simp only [fourPoleJunctionEdges, Finset.mem_biUnion, Finset.mem_univ, true_and]
    exact ⟨i, hjunc⟩

lemma fourPoleWalk_same_fiber_of_no_junction {Letter : Type v} (Q : Letter -> FourPole)
    {n : Nat} [NeZero n] (W : Fin n -> Letter) (hn2 : 2 <= n) :
    ∀ {u v : FourPoleWordVertex Q W}
      (p : (fourPoleCircularGraph Q W).Walk u v),
      (p.edges.filter fun e => e ∈ fourPoleJunctionEdges Q W) = [] →
      ∀ w ∈ p.support, w.1 = u.1
  | u, _, .nil, hno => by
    intro w hw
    simp only [Walk.support_nil, List.mem_singleton] at hw
    subst hw
    rfl
  | u, v, .cons (v := v_mid) hadj p', hno => by
    rw [Walk.edges_cons, List.filter_cons] at hno
    by_cases hjunc : s(u, v_mid) ∈ fourPoleJunctionEdges Q W
    · have hdec : decide (s(u, v_mid) ∈ fourPoleJunctionEdges Q W) = true := decide_eq_true hjunc
      rw [hdec] at hno
      dsimp at hno
      cases hno
    · have hdec : decide (s(u, v_mid) ∈ fourPoleJunctionEdges Q W) = false := decide_eq_false hjunc
      rw [hdec] at hno
      dsimp at hno
      have hedge := fourPole_edge_cases Q W hn2 hadj
      have hu_eq : u.1 = v_mid.1 := by
        rcases hedge with hj | heq
        · exact False.elim (hjunc hj)
        · exact heq
      have ih' := fourPoleWalk_same_fiber_of_no_junction Q W hn2 p' hno
      intro w hw
      simp only [Walk.support_cons, List.mem_cons] at hw
      rcases hw with rfl | hw
      · rfl
      · rw [hu_eq]
        exact ih' w hw

lemma fourPoleJunction_endpoints_ne {Letter : Type v} (Q : Letter -> FourPole)
    {n : Nat} [NeZero n] (W : Fin n -> Letter) (hn2 : 2 <= n)
    {u v : FourPoleWordVertex Q W}
    (hjunc : s(u, v) ∈ fourPoleJunctionEdges Q W) :
    u.1 ≠ v.1 := by
  simp only [fourPoleJunctionEdges, Finset.mem_biUnion, Finset.mem_univ, true_and, fourPoleJunction, Finset.mem_image] at hjunc
  obtain ⟨i, lane, he_eq⟩ := hjunc
  rw [Sym2.eq_iff] at he_eq
  rcases he_eq with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · have hu : u.1 = i := (congrArg (fun z : FourPoleWordVertex Q W => z.1) h1).symm
    have hv : v.1 = finNext n i := (congrArg (fun z : FourPoleWordVertex Q W => z.1) h2).symm
    rw [hu, hv]
    exact (finNext_ne_self_of_two_le hn2 i).symm
  · have hv : v.1 = i := (congrArg (fun z : FourPoleWordVertex Q W => z.1) h1).symm
    have hu : u.1 = finNext n i := (congrArg (fun z : FourPoleWordVertex Q W => z.1) h2).symm
    rw [hu, hv]
    exact finNext_ne_self_of_two_le hn2 i

lemma fourPoleWalk_one_junction_start_ne_end {Letter : Type v} (Q : Letter -> FourPole)
    {n : Nat} [NeZero n] (W : Fin n -> Letter) (hn2 : 2 <= n) :
    ∀ {u v : FourPoleWordVertex Q W}
      (p : (fourPoleCircularGraph Q W).Walk u v),
      (p.edges.filter fun e => e ∈ fourPoleJunctionEdges Q W).length = 1 →
      u.1 ≠ v.1
  | u, _, .nil, hlen => by
    simp only [Walk.edges_nil, List.filter_nil, List.length_nil] at hlen
    omega
  | u, v, .cons (v := v_mid) hadj p', hlen => by
    rw [Walk.edges_cons, List.filter_cons] at hlen
    by_cases hjunc : s(u, v_mid) ∈ fourPoleJunctionEdges Q W
    · have hdec : decide (s(u, v_mid) ∈ fourPoleJunctionEdges Q W) = true := decide_eq_true hjunc
      rw [hdec] at hlen
      dsimp at hlen
      have hlen' : (p'.edges.filter fun e => e ∈ fourPoleJunctionEdges Q W).length = 0 := by omega
      have hnil : (p'.edges.filter fun e => e ∈ fourPoleJunctionEdges Q W) = [] :=
        List.length_eq_zero_iff.mp hlen'
      have hsame := fourPoleWalk_same_fiber_of_no_junction Q W hn2 p' hnil
      have hv_eq : v.1 = v_mid.1 := hsame v (Walk.end_mem_support p')
      rw [hv_eq]
      exact fourPoleJunction_endpoints_ne Q W hn2 hjunc
    · have hdec : decide (s(u, v_mid) ∈ fourPoleJunctionEdges Q W) = false := decide_eq_false hjunc
      rw [hdec] at hlen
      dsimp at hlen
      have hedge := fourPole_edge_cases Q W hn2 hadj
      have hu_eq : u.1 = v_mid.1 := by
        rcases hedge with hj | heq
        · exact False.elim (hjunc hj)
        · exact heq
      have ih' := fourPoleWalk_one_junction_start_ne_end Q W hn2 p' hlen
      rw [hu_eq]
      exact ih'

lemma fourPoleJunction_incident_unique {Letter : Type v} (Q : Letter -> FourPole)
    {n : Nat} [NeZero n] (W : Fin n -> Letter)
    (hwell : ∀ i, (Q (W i)).IsWellFormed)
    (w : FourPoleWordVertex Q W) :
    ((fourPoleJunctionEdges Q W).filter (fun e => w ∈ e)).card ≤ 1 := by
  dsimp [fourPoleJunctionEdges]
  have hinc : ∀ e ∈ fourPoleJunctionEdges Q W, w ∈ e →
      (∃ lane : Fin 2, w.2 = (Q (W w.1)).right lane ∧ e = s(w, ⟨finNext n w.1, (Q (W (finNext n w.1))).left lane⟩)) ∨
      (∃ lane : Fin 2, w.2 = (Q (W w.1)).left lane ∧ e = s(⟨myFinPrev n w.1, (Q (W (myFinPrev n w.1))).right lane⟩, w)) := by
    intro e he hwe
    simp only [fourPoleJunctionEdges, Finset.mem_biUnion, Finset.mem_univ, true_and, fourPoleJunction, Finset.mem_image] at he
    obtain ⟨i, lane, rfl⟩ := he
    simp only [Sym2.mem_iff] at hwe
    rcases w with ⟨w1, w2⟩
    rcases hwe with hw1 | hw2
    · left
      have ⟨hi_eq, hw_heq⟩ := PSigma.ext_iff.mp hw1
      dsimp at hi_eq hw_heq
      subst hi_eq
      have hw_eq : w2 = (Q (W w1)).right lane := eq_of_heq hw_heq
      refine ⟨lane, hw_eq, ?_⟩
      subst hw_eq
      rfl
    · right
      have ⟨hi_eq, hw_heq⟩ := PSigma.ext_iff.mp hw2
      dsimp at hi_eq hw_heq
      subst hi_eq
      have hw_eq : w2 = (Q (W (finNext n i))).left lane := eq_of_heq hw_heq
      refine ⟨lane, hw_eq, ?_⟩
      have hprev : i = myFinPrev n (finNext n i) := (myFinPrev_finNext n i).symm
      subst hw_eq
      rw [hprev]
      dsimp
      rw [finNext_myFinPrev]
  by_cases hright : ∃ lane : Fin 2, w.2 = (Q (W w.1)).right lane
  · obtain ⟨lane, hlane⟩ := hright
    have hleft_none : ∀ l2 : Fin 2, w.2 ≠ (Q (W w.1)).left l2 := by
      intro l2 heq
      rw [hlane] at heq
      exact (hwell w.1).2.2.1 l2 lane heq.symm
    have hsub : (fourPoleJunctionEdges Q W).filter (fun e => w ∈ e) ⊆
                {s(w, ⟨finNext n w.1, (Q (W (finNext n w.1))).left lane⟩)} := by
      intro e he
      simp only [Finset.mem_filter] at he
      rcases hinc e he.1 he.2 with ⟨l1, hl1, rfl⟩ | ⟨l2, hl2, rfl⟩
      · have : l1 = lane := (hwell w.1).2.1 (hl1.symm.trans hlane)
        subst this
        exact Finset.mem_singleton_self _
      · exact False.elim (hleft_none l2 hl2)
    exact (Finset.card_le_card hsub).trans (by simp)
  · by_cases hleft : ∃ lane : Fin 2, w.2 = (Q (W w.1)).left lane
    · obtain ⟨lane, hlane⟩ := hleft
      have hsub : (fourPoleJunctionEdges Q W).filter (fun e => w ∈ e) ⊆
                  {s(⟨myFinPrev n w.1, (Q (W (myFinPrev n w.1))).right lane⟩, w)} := by
        intro e he
        simp only [Finset.mem_filter] at he
        rcases hinc e he.1 he.2 with ⟨l1, hl1, rfl⟩ | ⟨l2, hl2, rfl⟩
        · exact False.elim (hright ⟨l1, hl1⟩)
        · have : l2 = lane := (hwell w.1).1 (hl2.symm.trans hlane)
          subst this
          exact Finset.mem_singleton_self _
      exact (Finset.card_le_card hsub).trans (by simp)
    · have hsub : (fourPoleJunctionEdges Q W).filter (fun e => w ∈ e) ⊆ ∅ := by
        intro e he
        simp only [Finset.mem_filter] at he
        rcases hinc e he.1 he.2 with ⟨l1, hl1, _⟩ | ⟨l2, hl2, _⟩
        · exact False.elim (hright ⟨l1, hl1⟩)
        · exact False.elim (hleft ⟨l2, hl2⟩)
      exact (Finset.card_le_card hsub).trans (by simp)

lemma fourPoleJunction_edges_disjoint {Letter : Type v} (Q : Letter -> FourPole)
    {n : Nat} [NeZero n] (W : Fin n -> Letter)
    (hwell : ∀ i, (Q (W i)).IsWellFormed)
    {e1 e2 : Sym2 (FourPoleWordVertex Q W)}
    (he1 : e1 ∈ fourPoleJunctionEdges Q W)
    (he2 : e2 ∈ fourPoleJunctionEdges Q W)
    (w : FourPoleWordVertex Q W)
    (hw1 : w ∈ e1) (hw2 : w ∈ e2) :
    e1 = e2 := by
  have hcard := fourPoleJunction_incident_unique Q W hwell w
  have h1 : e1 ∈ (fourPoleJunctionEdges Q W).filter (fun e => w ∈ e) := by
    simp only [Finset.mem_filter]; exact ⟨he1, hw1⟩
  have h2 : e2 ∈ (fourPoleJunctionEdges Q W).filter (fun e => w ∈ e) := by
    simp only [Finset.mem_filter]; exact ⟨he2, hw2⟩
  by_contra hne
  have hpair : {e1, e2} ⊆ (fourPoleJunctionEdges Q W).filter (fun e => w ∈ e) := by
    intro e he
    simp only [Finset.mem_insert, Finset.mem_singleton] at he
    rcases he with rfl | rfl <;> assumption
  have h2le : 2 ≤ ((fourPoleJunctionEdges Q W).filter (fun e => w ∈ e)).card := by
    have hc := Finset.card_le_card hpair
    have hpcard : ({e1, e2} : Finset (Sym2 (FourPoleWordVertex Q W))).card = 2 :=
      Finset.card_pair hne
    rw [hpcard] at hc
    exact hc
  omega

lemma fourPoleWalk_no_consecutive_junction {Letter : Type v} (Q : Letter -> FourPole)
    {n : Nat} [NeZero n] (W : Fin n -> Letter)
    (hwell : ∀ i, (Q (W i)).IsWellFormed)
    {u v w : FourPoleWordVertex Q W}
    (hadj1 : (fourPoleCircularGraph Q W).Adj u v)
    (hadj2 : (fourPoleCircularGraph Q W).Adj v w)
    (hjunc1 : s(u, v) ∈ fourPoleJunctionEdges Q W)
    (hjunc2 : s(v, w) ∈ fourPoleJunctionEdges Q W) :
    u = w := by
  have heq := fourPoleJunction_edges_disjoint Q W hwell hjunc1 hjunc2 v
    (by simp) (by simp)
  rw [Sym2.eq_iff] at heq
  rcases heq with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · subst h1 h2; exact False.elim (hadj1.ne rfl)
  · exact h1

theorem matchWalk3 {V : Type*} {G : SimpleGraph V} :
    ∀ {u v : V} (p : G.Walk u v), p.length = 3 →
      ∃ (v1 v2 : V) (h1 : G.Adj u v1) (h2 : G.Adj v1 v2) (h3 : G.Adj v2 v),
        p = Walk.cons h1 (Walk.cons h2 (Walk.cons h3 Walk.nil))
  | u, v, .cons h1 (.cons h2 (.cons h3 .nil)), _ =>
    ⟨_, _, h1, h2, h3, rfl⟩
  | _, _, .nil, h => by dsimp [Walk.length] at h; omega
  | _, _, .cons _ .nil, h => by dsimp [Walk.length] at h; omega
  | _, _, .cons _ (.cons _ .nil), h => by dsimp [Walk.length] at h; omega
  | _, _, .cons _ (.cons _ (.cons _ (.cons _ _))), h => by dsimp [Walk.length] at h; omega

theorem matchWalk4 {V : Type*} {G : SimpleGraph V} :
    ∀ {u v : V} (p : G.Walk u v), p.length = 4 →
      ∃ (v1 v2 v3 : V) (h1 : G.Adj u v1) (h2 : G.Adj v1 v2) (h3 : G.Adj v2 v3) (h4 : G.Adj v3 v),
        p = Walk.cons h1 (Walk.cons h2 (Walk.cons h3 (Walk.cons h4 Walk.nil)))
  | u, v, .cons h1 (.cons h2 (.cons h3 (.cons h4 .nil))), _ =>
    ⟨_, _, _, h1, h2, h3, h4, rfl⟩
  | _, _, .nil, h => by dsimp [Walk.length] at h; omega
  | _, _, .cons _ .nil, h => by dsimp [Walk.length] at h; omega
  | _, _, .cons _ (.cons _ .nil), h => by dsimp [Walk.length] at h; omega
  | _, _, .cons _ (.cons _ (.cons _ .nil)), h => by dsimp [Walk.length] at h; omega
  | _, _, .cons _ (.cons _ (.cons _ (.cons _ (.cons _ _)))), h => by dsimp [Walk.length] at h; omega


theorem fourPoleCircularCycle_length_local_of_girth
    {Letter : Type v} (Q : Letter -> FourPole)
    {n : Nat} [NeZero n] (W : Fin n -> Letter) (hn2 : 2 <= n)
    (hgirth : ∀ i, 5 <= (Q (W i)).graph.girth)
    (z : FourPoleWordVertex Q W)
    (p : (fourPoleCircularGraph Q W).Walk z z) (hp : p.IsCycle)
    (hlocal : (walkVisitedBlocks
      (fun w : FourPoleWordVertex Q W => w.1) p).card <= 1) :
    5 <= p.length := by
  by_contra hlt5
  push Not at hlt5
  rcases z with ⟨i, zv⟩
  let B := walkVisitedBlocks (fun w : FourPoleWordVertex Q W => w.1) p
  have hiz : i ∈ B := by
    simp only [B, walkVisitedBlocks, Finset.mem_image]
    exact ⟨⟨i, zv⟩, List.mem_toFinset.mpr (Walk.start_mem_support p), rfl⟩
  have hBsub : B ⊆ {i} := by
    intro j hj
    by_contra hji
    have hne : i ≠ j := by
      simp only [Finset.mem_singleton] at hji
      exact fun hij => hji hij.symm
    have hpair : ({i, j} : Finset (Fin n)) ⊆ B := by
      intro k hk
      simp only [Finset.mem_insert, Finset.mem_singleton] at hk
      rcases hk with rfl | rfl
      · exact hiz
      · exact hj
    have hc := Finset.card_le_card hpair
    have hpairs : ({i, j} : Finset (Fin n)).card = 2 := Finset.card_pair hne
    rw [hpairs] at hc
    have hBc : B.card <= 1 := by simpa [B] using hlocal
    omega
  have hblock : ∀ w ∈ p.support, w.1 = i := by
    intro w hw
    have hwB : w.1 ∈ B := by
      simp only [B, walkVisitedBlocks, Finset.mem_image]
      exact ⟨w, List.mem_toFinset.mpr hw, rfl⟩
    simpa using hBsub hwB
  have hlocalAdj : ∀ {a b : (Q (W i)).Vertex},
      (fourPoleCircularGraph Q W).Adj ⟨i, a⟩ ⟨i, b⟩ ->
        (Q (W i)).graph.Adj a b := by
    intro a b hab
    change (SimpleGraph.fromRel (fourPoleCircularRel Q W)).Adj ⟨i, a⟩ ⟨i, b⟩ at hab
    rw [SimpleGraph.fromRel_adj] at hab
    have hno : ∀ {a b : (Q (W i)).Vertex},
        fourPoleJunctionRel Q W ⟨i, a⟩ ⟨i, b⟩ -> False := by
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
  have hlen3or4 : p.length = 3 ∨ p.length = 4 := by
    have h3 := hp.three_le_length
    omega
  rcases hlen3or4 with hlen3 | hlen4
  · obtain ⟨v1, v2, h1, h2, h3, rfl⟩ := matchWalk3 p hlen3
    have hv1 : v1.1 = i := hblock v1 (by simp [Walk.support_cons])
    have hv2 : v2.1 = i := hblock v2 (by simp [Walk.support_cons])
    rcases v1 with ⟨j1, v1⟩
    rcases v2 with ⟨j2, v2⟩
    dsimp at hv1 hv2
    subst j1
    subst j2
    let f : (Q (W i)).graph →g fourPoleCircularGraph Q W :=
      { toFun := fun a => ⟨i, a⟩
        map_rel' := by
          intro a b hab
          simpa [fourPoleFiberCast] using
            (fourPoleFiberCast_adj Q W (i := i) (l := W i) rfl hab) }
    let q : (Q (W i)).graph.Walk zv zv :=
      Walk.cons (hlocalAdj h1) (Walk.cons (hlocalAdj h2) (Walk.cons (hlocalAdj h3) Walk.nil))
    have hmap : q.map f = Walk.cons h1 (Walk.cons h2 (Walk.cons h3 Walk.nil)) := by
      simp [q, f]
    have hq : q.IsCycle := by
      have hf : Function.Injective f := by
        intro a b hab
        injection hab
      apply (Walk.isCycle_map_iff_of_injective hf).mp
      rw [hmap]
      exact hp
    have hg := hgirth i
    have hgn : 5 <= q.length := hg.trans (girth_le_cycle_length q hq)
    simp [q] at hgn
  · obtain ⟨v1, v2, v3, h1, h2, h3, h4, rfl⟩ := matchWalk4 p hlen4
    have hv1 : v1.1 = i := hblock v1 (by simp [Walk.support_cons])
    have hv2 : v2.1 = i := hblock v2 (by simp [Walk.support_cons])
    have hv3 : v3.1 = i := hblock v3 (by simp [Walk.support_cons])
    rcases v1 with ⟨j1, v1⟩
    rcases v2 with ⟨j2, v2⟩
    rcases v3 with ⟨j3, v3⟩
    dsimp at hv1 hv2 hv3
    subst j1
    subst j2
    subst j3
    let f : (Q (W i)).graph →g fourPoleCircularGraph Q W :=
      { toFun := fun a => ⟨i, a⟩
        map_rel' := by
          intro a b hab
          simpa [fourPoleFiberCast] using
            (fourPoleFiberCast_adj Q W (i := i) (l := W i) rfl hab) }
    let q : (Q (W i)).graph.Walk zv zv :=
      Walk.cons (hlocalAdj h1) (Walk.cons (hlocalAdj h2)
        (Walk.cons (hlocalAdj h3) (Walk.cons (hlocalAdj h4) Walk.nil)))
    have hmap : q.map f = Walk.cons h1 (Walk.cons h2 (Walk.cons h3 (Walk.cons h4 Walk.nil))) := by
      simp [q, f]
    have hq : q.IsCycle := by
      have hf : Function.Injective f := by
        intro a b hab
        injection hab
      apply (Walk.isCycle_map_iff_of_injective hf).mp
      rw [hmap]
      exact hp
    have hg := hgirth i
    have hgn : 5 <= q.length := hg.trans (girth_le_cycle_length q hq)
    simp [q] at hgn

/-- Local-cycle half of the distance-controlled closure lemma, specialized
to admissible poles. -/
theorem fourPoleCircularCycle_length_local
    {Letter : Type v} (Q : Letter -> FourPole)
    {n : Nat} [NeZero n] (W : Fin n -> Letter) (hn2 : 2 <= n)
    (hadmissible : ∀ i, CutAdmissibleFourPole (Q (W i)))
    (_htwo : FourPoleTwoJunctionCycleCondition Q W)
    (z : FourPoleWordVertex Q W)
    (p : (fourPoleCircularGraph Q W).Walk z z) (hp : p.IsCycle)
    (hlocal : (walkVisitedBlocks
      (fun w : FourPoleWordVertex Q W => w.1) p).card <= 1) :
    5 <= p.length :=
  fourPoleCircularCycle_length_local_of_girth Q W hn2
    (fun i => (hadmissible i).2.2.2.1) z p hp hlocal

/-- Junction-cycle half of the distance-controlled closure lemma, using only
pole well-formedness and the two-junction cycle condition. -/
theorem fourPoleCircularCycle_length_junction_of_wellFormed
    {Letter : Type v} (Q : Letter -> FourPole)
    {n : Nat} [NeZero n] (W : Fin n -> Letter) (hn2 : 2 <= n)
    (hwell : ∀ i, (Q (W i)).IsWellFormed)
    (htwo : FourPoleTwoJunctionCycleCondition Q W)
    (z : FourPoleWordVertex Q W)
    (p : (fourPoleCircularGraph Q W).Walk z z) (hp : p.IsCycle)
    (hjunction : 2 <= (walkVisitedBlocks
      (fun w : FourPoleWordVertex Q W => w.1) p).card) :
    5 <= p.length := by
  let k := (p.edges.filter fun e => e ∈ fourPoleJunctionEdges Q W).length
  have hk_le : k <= p.length := by
    dsimp [k]
    rw [← Walk.length_edges p]
    exact List.length_filter_le _ _
  by_cases hk2 : k = 2
  · exact htwo z p hp hk2
  by_cases hk0 : k = 0
  · have hnil : (p.edges.filter fun e => e ∈ fourPoleJunctionEdges Q W) = [] :=
      List.length_eq_zero_iff.mp hk0
    have hsame := fourPoleWalk_same_fiber_of_no_junction Q W hn2 p hnil
    have hsub : walkVisitedBlocks (fun w : FourPoleWordVertex Q W => w.1) p ⊆ {z.1} := by
      intro i hi
      simp only [walkVisitedBlocks, Finset.mem_image] at hi
      obtain ⟨w, hw, rfl⟩ := hi
      simp only [Finset.mem_singleton]
      exact hsame w (List.mem_toFinset.mp hw)
    have hcard1 : (walkVisitedBlocks (fun w : FourPoleWordVertex Q W => w.1) p).card <= 1 := by
      have hc := Finset.card_le_card hsub
      simp only [Finset.card_singleton] at hc
      exact hc
    omega
  by_cases hk1 : k = 1
  · have hne := fourPoleWalk_one_junction_start_ne_end Q W hn2 p hk1
    exact False.elim (hne rfl)
  have hk_ge3 : 3 <= k := by omega
  by_contra h_lt5
  push Not at h_lt5
  by_cases hlen3 : p.length = 3
  · obtain ⟨v1, v2, hadj1, hadj2, hadj3, rfl⟩ := matchWalk3 p hlen3
    dsimp [k] at hk_ge3
    simp only [List.filter_cons, List.filter_nil] at hk_ge3
    have hnodup := hp.2
    simp only [Walk.support_cons, Walk.support_nil, List.tail_cons, List.nodup_cons, List.mem_cons, List.not_mem_nil, not_or] at hnodup
    by_cases hj1 : s(z, v1) ∈ fourPoleJunctionEdges Q W
    · by_cases hj2 : s(v1, v2) ∈ fourPoleJunctionEdges Q W
      · by_cases hj3 : s(v2, z) ∈ fourPoleJunctionEdges Q W
        · have hz_eq_v2 := fourPoleWalk_no_consecutive_junction Q W hwell hadj1 hadj2 hj1 hj2
          exact hnodup.2.1.1 hz_eq_v2.symm
        · simp [hj1, hj2, hj3] at hk_ge3
      · by_cases hj3 : s(v2, z) ∈ fourPoleJunctionEdges Q W <;>
          simp [hj1, hj2, hj3] at hk_ge3
    · by_cases hj2 : s(v1, v2) ∈ fourPoleJunctionEdges Q W
      · by_cases hj3 : s(v2, z) ∈ fourPoleJunctionEdges Q W <;>
          simp [hj1, hj2, hj3] at hk_ge3
      · by_cases hj3 : s(v2, z) ∈ fourPoleJunctionEdges Q W <;>
          simp [hj1, hj2, hj3] at hk_ge3
  by_cases hlen4 : p.length = 4
  · obtain ⟨v1, v2, v3, hadj1, hadj2, hadj3, hadj4, rfl⟩ := matchWalk4 p hlen4
    dsimp [k] at hk_ge3
    simp only [List.filter_cons, List.filter_nil] at hk_ge3
    have hnodup := hp.2
    simp only [Walk.support_cons, Walk.support_nil, List.tail_cons, List.nodup_cons, List.mem_cons, List.not_mem_nil, not_or] at hnodup
    have hno12 : ¬ (s(z, v1) ∈ fourPoleJunctionEdges Q W ∧
        s(v1, v2) ∈ fourPoleJunctionEdges Q W) := by
      rintro ⟨h1, h2⟩
      have heq := fourPoleWalk_no_consecutive_junction Q W hwell hadj1 hadj2 h1 h2
      exact hnodup.2.1.2.1 heq.symm
    have hno23 : ¬ (s(v1, v2) ∈ fourPoleJunctionEdges Q W ∧
        s(v2, v3) ∈ fourPoleJunctionEdges Q W) := by
      rintro ⟨h1, h2⟩
      have heq := fourPoleWalk_no_consecutive_junction Q W hwell hadj2 hadj3 h1 h2
      exact hnodup.1.2.1 heq
    have hno34 : ¬ (s(v2, v3) ∈ fourPoleJunctionEdges Q W ∧
        s(v3, z) ∈ fourPoleJunctionEdges Q W) := by
      rintro ⟨h1, h2⟩
      have heq := fourPoleWalk_no_consecutive_junction Q W hwell hadj3 hadj4 h1 h2
      exact hnodup.2.1.2.1 heq
    have hno41 : ¬ (s(v3, z) ∈ fourPoleJunctionEdges Q W ∧
        s(z, v1) ∈ fourPoleJunctionEdges Q W) := by
      rintro ⟨h1, h2⟩
      have heq := fourPoleWalk_no_consecutive_junction Q W hwell hadj4 hadj1 h1 h2
      exact hnodup.1.2.1 heq.symm
    by_cases hj1 : s(z, v1) ∈ fourPoleJunctionEdges Q W <;>
      by_cases hj2 : s(v1, v2) ∈ fourPoleJunctionEdges Q W <;>
      by_cases hj3 : s(v2, v3) ∈ fourPoleJunctionEdges Q W <;>
      by_cases hj4 : s(v3, z) ∈ fourPoleJunctionEdges Q W
    all_goals
      simp [hj1, hj2, hj3, hj4] at hk_ge3
    all_goals
      first
      | exact (hno12 ⟨hj1, hj2⟩).elim
      | exact (hno23 ⟨hj2, hj3⟩).elim
      | exact (hno34 ⟨hj3, hj4⟩).elim
  have h_plen : 3 <= p.length := hp.three_le_length
  omega

/-- Junction-cycle half of the distance-controlled closure lemma.  Split the
cycle at changes of pole, cancel immediate repetitions, and use the local
terminal distances; the exactly-two-junction case is `htwo`. -/
theorem fourPoleCircularCycle_length_junction
    {Letter : Type v} (Q : Letter -> FourPole)
    {n : Nat} [NeZero n] (W : Fin n -> Letter) (hn2 : 2 <= n)
    (hadmissible : ∀ i, CutAdmissibleFourPole (Q (W i)))
    (htwo : FourPoleTwoJunctionCycleCondition Q W)
    (z : FourPoleWordVertex Q W)
    (p : (fourPoleCircularGraph Q W).Walk z z) (hp : p.IsCycle)
    (hjunction : 2 <= (walkVisitedBlocks
      (fun w : FourPoleWordVertex Q W => w.1) p).card) :
    5 <= p.length :=
  fourPoleCircularCycle_length_junction_of_wellFormed Q W hn2
    (fun i => (hadmissible i).1) htwo z p hp hjunction

theorem fourPole_distanceControlledClosure_girth_lower
    {Letter : Type v} (Q : Letter -> FourPole)
    {n : Nat} [NeZero n] (W : Fin n -> Letter) (hn2 : 2 <= n)
    (hadmissible : ∀ i, CutAdmissibleFourPole (Q (W i)))
    (htwo : FourPoleTwoJunctionCycleCondition Q W) :
    5 <= (fourPoleCircularGraph Q W).girth := by
  let : Nonempty (FourPoleWordVertex Q W) :=
    ⟨⟨0, (Q (W 0)).left 0⟩⟩
  apply girth_lower_of_cycle_lengths 5
  · apply SimpleGraph.not_isAcyclic_of_two_le_degree
    intro z
    have hc := fourPoleCircularGraph_cubic Q W hn2
      (fun i => (hadmissible i).1) (fun i => (hadmissible i).2.1)
    rw [← incident_card_eq_degree]
    rw [hc z]
    omega
  · intro z p hp
    apply cycle_length_lower_of_visitedBlocks
      (fun w : FourPoleWordVertex Q W => w.1) p 5
    · exact fourPoleCircularCycle_length_local Q W hn2 hadmissible htwo z p hp
    · exact fourPoleCircularCycle_length_junction Q W hn2 hadmissible htwo z p hp

end SnarkBounds
