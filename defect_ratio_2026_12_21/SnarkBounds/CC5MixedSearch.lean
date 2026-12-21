module

public import SnarkBounds.CC5MixedCycle
public import SnarkBounds.CC5MixedStateTable

@[expose] public section

/-
# Depth-bounded excursion and arc searches

`excRoot` and `arcRoot` decide the excursion and arc conditions of
`CC5MixedCycle.Background` over the state table `stateList`; their soundness is
proved here, so the finite checks (`CC5MixedChecks`, `CC5MixedArcChunk*`) yield
the abstract background hypotheses.
-/


namespace SnarkBounds
namespace CC5MixedAutomaton

open SnarkBounds.CC5MixedCycle SnarkBounds.CC5MixedPole

/-- Closing test at a node: every background state `e` in `close` that can close
the path within budget four carries the excursion bound. -/
def closeChk (close : List St) (last : St) (c w : Nat) : Bool :=
  close.all fun e =>
    if c + cost last e ≤ 4 then decide (3 ≤ c + cost last e) && decide (w ≤ 2) else true

def excNode (ω : St → Nat) (close : List St) : Nat → St → Nat → Nat → Bool
  | 0, last, c, w => closeChk close last c w
  | f + 1, last, c, w =>
    closeChk close last c w &&
    stateList.all fun x =>
      if nonHomog x && decide (c + cost last x ≤ 4) then
        excNode ω close f x (c + cost last x) (w + ω x)
      else true

/-- Excursion check from the given background starts. -/
def excRoot (ω : St → Nat) (close starts : List St) : Bool :=
  starts.all fun b =>
    stateList.all fun x =>
      if nonHomog x && decide (cost b x ≤ 4) then
        excNode ω close 4 x (cost b x) (ω x)
      else true

def arcNode (close : List St) : Nat → St → Nat → Bool
  | 0, last, c => close.all fun e => decide (3 < c + cost last e)
  | f + 1, last, c =>
    close.all (fun e => decide (3 < c + cost last e)) &&
    stateList.all fun x =>
      if nonHomog x && decide (c + cost last x ≤ 3) then
        arcNode close f x (c + cost last x)
      else true

/-- Arc check: every walk from a start to a closing background through
non-background states costs at least four. -/
def arcRoot (close starts : List St) : Bool :=
  starts.all fun b =>
    close.all (fun e => decide (3 < cost b e)) &&
    stateList.all fun x =>
      if nonHomog x && decide (cost b x ≤ 3) then
        arcNode close 3 x (cost b x)
      else true

/-! ## Soundness of the searches -/

theorem pc_cons_cons' (cost' : St → St → Nat) (a b : St) (l : List St) :
    pc cost' (a :: b :: l) = cost' a b + pc cost' (b :: l) := rfl

theorem pc_snoc_ge (cost' : St → St → Nat) : ∀ (X : List St) (e : St),
    pc cost' X ≤ pc cost' (X ++ [e])
  | [], _ => by simp [pc]
  | [a], e => by simp [pc]
  | a :: a2 :: X, e => by
    have ih : pc cost' (a2 :: X) ≤ pc cost' (a2 :: (X ++ [e])) := pc_snoc_ge cost' (a2 :: X) e
    show pc cost' (a :: a2 :: X) ≤ pc cost' (a :: a2 :: (X ++ [e]))
    rw [pc_cons_cons', pc_cons_cons']
    omega

theorem count_bound (cost' : St → St → Nat) (P : St → Prop)
    (hpos : ∀ a b, P b → 1 ≤ cost' a b) (b : St) (m : List St) (e : St)
    (hm : ∀ x ∈ m, P x) :
    m.length ≤ pc cost' (b :: (m ++ [e])) := by
  have h1 := count_le_pc cost' P hpos m b hm
  have h2 : pc cost' (b :: m) ≤ pc cost' (b :: (m ++ [e])) := pc_snoc_ge cost' (b :: m) e
  omega

theorem excNode_sound (ω : St → Nat) (close : List St) :
    ∀ (f : Nat) (last : St) (c w : Nat) (y : List St),
      excNode ω close f last c w = true → y.length ≤ f →
      (∀ z ∈ y, z ∈ stateList ∧ nonHomog z = true) →
      ∀ e ∈ close, c + pc cost (last :: (y ++ [e])) ≤ 4 →
        3 ≤ c + pc cost (last :: (y ++ [e])) ∧ w + sumW ω y ≤ 2
  | f, last, c, w, [], hnode, _, _, e, he, hle => by
    have hcl : closeChk close last c w = true := by
      cases f with
      | zero => simpa [excNode] using hnode
      | succ f' => exact (Bool.and_eq_true _ _).mp hnode |>.1
    have hall := List.all_eq_true.mp hcl e he
    have hc : c + cost last e ≤ 4 := by simpa [pc] using hle
    rw [ite_eq_left hc] at hall
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hall
    have hpc : pc cost (last :: (([] : List St) ++ [e])) = cost last e := by simp [pc]
    rw [hpc]
    simp only [sumW, List.map_nil, List.sum_nil]
    omega
  | f, last, c, w, x :: y, hnode, hlen, hmem, e, he, hle => by
    cases f with
    | zero => simp at hlen
    | succ f' =>
      have hstep := ((Bool.and_eq_true _ _).mp hnode).2
      have hx := hmem x (by simp)
      have hxnh : nonHomog x = true := hx.2
      have hxS : x ∈ stateList := hx.1
      have hsplit : pc cost (last :: ((x :: y) ++ [e])) =
          cost last x + pc cost (x :: (y ++ [e])) := by
        simp only [List.cons_append]
        rw [pc_cons_cons']
      have hle' := hle
      rw [hsplit] at hle'
      have hcx : c + cost last x ≤ 4 := by omega
      have hcond : (nonHomog x && decide (c + cost last x ≤ 4)) = true := by
        simp [hxnh, hcx]
      have hstepx : excNode ω close f' x (c + cost last x) (w + ω x) = true := by
        have := List.all_eq_true.mp hstep x hxS
        rw [ite_eq_left hcond] at this
        exact this
      have ih := excNode_sound ω close f' x (c + cost last x) (w + ω x) y hstepx
        (by simp at hlen; omega) (fun z hz => hmem z (by simp [hz])) e he
        (by omega)
      rw [hsplit]
      have hs : sumW ω (x :: y) = ω x + sumW ω y := by simp [sumW]
      rw [hs]
      omega

theorem arcNode_sound (close : List St) :
    ∀ (f : Nat) (last : St) (c : Nat) (y : List St),
      arcNode close f last c = true → y.length ≤ f →
      (∀ z ∈ y, z ∈ stateList ∧ nonHomog z = true) →
      ∀ e ∈ close, 4 ≤ c + pc cost (last :: (y ++ [e]))
  | f, last, c, [], hnode, _, _, e, he => by
    have hall : close.all (fun e => decide (3 < c + cost last e)) = true := by
      cases f with
      | zero => simpa [arcNode] using hnode
      | succ f' => exact ((Bool.and_eq_true _ _).mp hnode).1
    have h3 := List.all_eq_true.mp hall e he
    simp only [decide_eq_true_eq] at h3
    have hpc : pc cost (last :: (([] : List St) ++ [e])) = cost last e := by simp [pc]
    rw [hpc]
    omega
  | f, last, c, x :: y, hnode, hlen, hmem, e, he => by
    cases f with
    | zero => simp at hlen
    | succ f' =>
      have hstep := ((Bool.and_eq_true _ _).mp hnode).2
      have hx := hmem x (by simp)
      have hxnh : nonHomog x = true := hx.2
      have hxS : x ∈ stateList := hx.1
      have hsplit : pc cost (last :: ((x :: y) ++ [e])) =
          cost last x + pc cost (x :: (y ++ [e])) := by
        simp only [List.cons_append]
        rw [pc_cons_cons']
      rw [hsplit]
      by_cases hcx : c + cost last x ≤ 3
      · have hcond : (nonHomog x && decide (c + cost last x ≤ 3)) = true := by
          simp [hxnh, hcx]
        have hstepx : arcNode close f' x (c + cost last x) = true := by
          have := List.all_eq_true.mp hstep x hxS
          rw [ite_eq_left hcond] at this
          exact this
        have ih := arcNode_sound close f' x (c + cost last x) y hstepx
          (by simp at hlen; omega) (fun z hz => hmem z (by simp [hz])) e he
        omega
      · omega

theorem excRoot_sound (ω : St → Nat) (close starts : List St)
    (h : excRoot ω close starts = true) :
    ∀ b ∈ starts, ∀ (m : List St), m ≠ [] → (∀ z ∈ m, z ∈ stateList ∧ nonHomog z = true) →
      m.length ≤ 4 → ∀ e ∈ close, pc cost (b :: (m ++ [e])) ≤ 4 →
        3 ≤ pc cost (b :: (m ++ [e])) ∧ sumW ω m ≤ 2 := by
  intro b hb m hne hmem hlen e he hle
  cases m with
  | nil => exact absurd rfl hne
  | cons x y =>
    have hb' := List.all_eq_true.mp h b hb
    have hx := hmem x (by simp)
    have hxnh : nonHomog x = true := hx.2
    have hxS : x ∈ stateList := hx.1
    have hsplit : pc cost (b :: ((x :: y) ++ [e])) =
        cost b x + pc cost (x :: (y ++ [e])) := by
      simp only [List.cons_append]
      rw [pc_cons_cons']
    rw [hsplit] at hle
    have hc4 : cost b x ≤ 4 := by omega
    have hcond : (nonHomog x && decide (cost b x ≤ 4)) = true := by
      simp [hxnh, hc4]
    have hstepx : excNode ω close 4 x (cost b x) (ω x) = true := by
      have := List.all_eq_true.mp hb' x hxS
      rw [ite_eq_left hcond] at this
      exact this
    have hylen : y.length ≤ 4 := by simp at hlen; omega
    have ih := excNode_sound ω close 4 x (cost b x) (ω x) y hstepx hylen
      (fun z hz => hmem z (by simp [hz])) e he hle
    rw [hsplit]
    have hs : sumW ω (x :: y) = ω x + sumW ω y := by simp [sumW]
    rw [hs]
    omega

theorem arcRoot_sound (close starts : List St) (h : arcRoot close starts = true) :
    ∀ b ∈ starts, ∀ (m : List St), (∀ z ∈ m, z ∈ stateList ∧ nonHomog z = true) →
      m.length ≤ 3 → ∀ e ∈ close, 4 ≤ pc cost (b :: (m ++ [e])) := by
  intro b hb m hmem hlen e he
  have hb' := List.all_eq_true.mp h b hb
  cases m with
  | nil =>
    have h3 := List.all_eq_true.mp ((Bool.and_eq_true _ _).mp hb').1 e he
    simp only [decide_eq_true_eq] at h3
    have hpc : pc cost (b :: (([] : List St) ++ [e])) = cost b e := by simp [pc]
    rw [hpc]
    omega
  | cons x y =>
    have hx := hmem x (by simp)
    have hxnh : nonHomog x = true := hx.2
    have hxS : x ∈ stateList := hx.1
    have hsplit : pc cost (b :: ((x :: y) ++ [e])) =
        cost b x + pc cost (x :: (y ++ [e])) := by
      simp only [List.cons_append]
      rw [pc_cons_cons']
    rw [hsplit]
    by_cases hc3 : cost b x ≤ 3
    · have hcond : (nonHomog x && decide (cost b x ≤ 3)) = true := by
        simp [hxnh, hc3]
      have hstepx : arcNode close 3 x (cost b x) = true := by
        have := List.all_eq_true.mp ((Bool.and_eq_true _ _).mp hb').2 x hxS
        rw [ite_eq_left hcond] at this
        exact this
      have hylen : y.length ≤ 3 := by simp at hlen; omega
      have ih := arcNode_sound close 3 x (cost b x) y hstepx hylen
        (fun z hz => hmem z (by simp [hz])) e he
      omega
    · omega

/-- Arc check restricted to the table positions `[lo, lo + len)`. -/
def arcChunk (close starts : List St) (lo len : Nat) : Bool :=
  starts.all fun b =>
    close.all (fun e => decide (3 < cost b e)) &&
    ((stateList.drop lo).take len).all fun x =>
      if nonHomog x && decide (cost b x ≤ 3) then arcNode close 3 x (cost b x) else true

/-- Chunked `all`: a prefix of `c * k` positions passes if each `c`-block does. -/
theorem all_chunks (p : St → Bool) (c : Nat) (L : List St) :
    ∀ k : Nat, (∀ j < k, ((L.drop (c * j)).take c).all p = true) →
      (L.take (c * k)).all p = true
  | 0, _ => by simp
  | k + 1, h => by
    have ih := all_chunks p c L k (fun j hj => h j (by omega))
    have hk := h k (by omega)
    rw [Nat.mul_succ, List.take_add, List.all_append, ih, hk]
    simp

theorem arcChunk_part (close starts : List St) (lo len : Nat) (b : St)
    (hb : b ∈ starts) (h : arcChunk close starts lo len = true) :
    ((stateList.drop lo).take len).all (fun x =>
      if nonHomog x && decide (cost b x ≤ 3) then arcNode close 3 x (cost b x) else true) = true := by
  unfold arcChunk at h
  exact ((Bool.and_eq_true _ _).mp (List.all_eq_true.mp h b hb)).2

theorem arcRoot_of_four (close starts : List St)
    (h0 : arcChunk close starts 0 275 = true) (h1 : arcChunk close starts 275 275 = true)
    (h2 : arcChunk close starts 550 275 = true) (h3 : arcChunk close starts 825 275 = true)
    (hlen : stateList.length ≤ 1100) : arcRoot close starts = true := by
  unfold arcRoot
  apply List.all_eq_true.mpr
  intro b hb
  have hc : close.all (fun e => decide (3 < cost b e)) = true := by
    unfold arcChunk at h0
    exact ((Bool.and_eq_true _ _).mp (List.all_eq_true.mp h0 b hb)).1
  have hall : stateList.all (fun x =>
      if nonHomog x && decide (cost b x ≤ 3) then arcNode close 3 x (cost b x) else true) = true := by
    have hch : ∀ j < 4, ((stateList.drop (275 * j)).take 275).all (fun x =>
        if nonHomog x && decide (cost b x ≤ 3) then arcNode close 3 x (cost b x) else true) = true := by
      intro j hj
      match j, hj with
      | 0, _ => exact arcChunk_part _ _ _ _ b hb h0
      | 1, _ => exact arcChunk_part _ _ _ _ b hb h1
      | 2, _ => exact arcChunk_part _ _ _ _ b hb h2
      | 3, _ => exact arcChunk_part _ _ _ _ b hb h3
    have hall' := all_chunks _ 275 stateList 4 hch
    rw [List.take_of_length_le (by omega)] at hall'
    exact hall'
  exact (Bool.and_eq_true _ _).mpr ⟨hc, hall⟩

/-- Excursion check restricted to the table positions `[lo, lo + len)`. -/
def excChunk (ω : St → Nat) (close starts : List St) (lo len : Nat) : Bool :=
  starts.all fun b =>
    ((stateList.drop lo).take len).all fun x =>
      if nonHomog x && decide (cost b x ≤ 4) then excNode ω close 4 x (cost b x) (ω x) else true

theorem excRoot_of_four (ω : St → Nat) (close starts : List St)
    (h0 : excChunk ω close starts 0 275 = true) (h1 : excChunk ω close starts 275 275 = true)
    (h2 : excChunk ω close starts 550 275 = true) (h3 : excChunk ω close starts 825 275 = true)
    (hlen : stateList.length ≤ 1100) : excRoot ω close starts = true := by
  unfold excRoot
  apply List.all_eq_true.mpr
  intro b hb
  have hall : stateList.all (fun x =>
      if nonHomog x && decide (cost b x ≤ 4) then excNode ω close 4 x (cost b x) (ω x) else true) = true := by
    have hch : ∀ j < 4, ((stateList.drop (275 * j)).take 275).all (fun x =>
        if nonHomog x && decide (cost b x ≤ 4) then excNode ω close 4 x (cost b x) (ω x) else true) = true := by
      intro j hj
      have part : ∀ lo len, excChunk ω close starts lo len = true →
          ((stateList.drop lo).take len).all (fun x =>
            if nonHomog x && decide (cost b x ≤ 4) then excNode ω close 4 x (cost b x) (ω x) else true) = true := by
        intro lo len h
        unfold excChunk at h
        exact List.all_eq_true.mp h b hb
      match j, hj with
      | 0, _ => exact part _ _ h0
      | 1, _ => exact part _ _ h1
      | 2, _ => exact part _ _ h2
      | 3, _ => exact part _ _ h3
    have hall' := all_chunks _ 275 stateList 4 hch
    rw [List.take_of_length_le (by omega)] at hall'
    exact hall'
  exact hall

end CC5MixedAutomaton
end SnarkBounds
