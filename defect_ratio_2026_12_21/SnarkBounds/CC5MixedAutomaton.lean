module

public import SnarkBounds.CC5MixedChecks
public import SnarkBounds.CC5MixedArcChunk0
public import SnarkBounds.CC5MixedArcChunk1
public import SnarkBounds.CC5MixedArcChunk2
public import SnarkBounds.CC5MixedArcChunk3
public import SnarkBounds.CC5MixedExcChunk0
public import SnarkBounds.CC5MixedExcChunk1
public import SnarkBounds.CC5MixedExcChunk2
public import SnarkBounds.CC5MixedExcChunk3

@[expose] public section

/-
# The combined budget-four column automaton: background and closed words

Assembles the finite checks into the `Background` data of `CC5MixedCycle` and
proves the closed-word dichotomy for the checked automaton (`closed_word_small`).
-/


namespace SnarkBounds
namespace CC5MixedAutomaton

open SnarkBounds.CC5MixedCycle SnarkBounds.CC5MixedPole

theorem chk_excE : excRoot sz bStates bStates = true :=
  excRoot_of_four _ _ _ excChunk0_E excChunk1_E
    excChunk2_E excChunk3_E stateList_length_le

theorem chk_excO : excRoot csz oStates oStates = true :=
  excRoot_of_four _ _ _ excChunk0_O excChunk1_O
    excChunk2_O excChunk3_O stateList_length_le

theorem chk_arcBO : arcRoot oStates bStates = true :=
  arcRoot_of_four _ _ arcChunk0_BO arcChunk1_BO
    arcChunk2_BO arcChunk3_BO stateList_length_le

theorem chk_arcOB : arcRoot bStates oStates = true :=
  arcRoot_of_four _ _ arcChunk0_OB arcChunk1_OB
    arcChunk2_OB arcChunk3_OB stateList_length_le

/-! ## Abstract background data for the checked automaton -/

theorem mem_bStates_of_isB (s : St) (h : isB s) : s ∈ bStates := by
  simp only [isB, isBb, Bool.and_eq_true, beq_iff_eq] at h
  obtain ⟨⟨⟨ha, hb⟩, hla⟩, hlb⟩ := h
  obtain ⟨k, a, b, la, lb⟩ := s
  simp only at ha hb hla hlb
  subst ha hb hla hlb
  cases k <;> simp [bStates]

theorem mem_oStates_of_isO (s : St) (h : isO s) : s ∈ oStates := by
  simp only [isO, isOb, Bool.and_eq_true, beq_iff_eq] at h
  obtain ⟨⟨⟨ha, hb⟩, hla⟩, hlb⟩ := h
  obtain ⟨k, a, b, la, lb⟩ := s
  simp only at ha hb hla hlb
  subst ha hb hla hlb
  cases k <;> simp [oStates]

theorem nonHomog_of_not (s : St) (h1 : ¬ isB s) (h2 : ¬ isO s) : nonHomog s = true := by
  unfold isB at h1
  unfold isO at h2
  simp only [nonHomog, Bool.not_eq_true', Bool.or_eq_false_iff]
  exact ⟨by simpa using h1, by simpa using h2⟩

theorem nonHomog_isB (s : St) (h : nonHomog s = true) : ¬ isB s := by
  unfold isB
  simp only [nonHomog, Bool.not_eq_true', Bool.or_eq_false_iff] at h
  simpa using h.1

theorem nonHomog_isO (s : St) (h : nonHomog s = true) : ¬ isO s := by
  unfold isO
  simp only [nonHomog, Bool.not_eq_true', Bool.or_eq_false_iff] at h
  simpa using h.2

/-- The weight of a closed walk equals the boundary cardinality is proved in
`CC5MixedReflect`; here only the finite-state inputs are assembled. -/
theorem stateList_loc_pos (z : St) (hz : z ∈ stateList) (hnh : nonHomog z = true) :
    1 ≤ locS z := by
  have hall := chk_pos
  have h := List.all_eq_true.mp hall z hz
  simp only [Bool.or_eq_true, decide_eq_true_eq] at h
  rcases h with (h | h) | h
  · simp [nonHomog, h] at hnh
  · simp [nonHomog, h] at hnh
  · exact h

/-- Good states: the members of `stateList`. -/
def GoodS (s : St) : Prop := s ∈ stateList

theorem disj_BO (x : St) (h1 : isB x) (h2 : isO x) : False := by
  have hx := mem_bStates_of_isB x h1
  have hy := mem_oStates_of_isO x h2
  have := List.all_eq_true.mp (List.all_eq_true.mp chk_disj x hx) x hy
  simp at this

theorem pos_of_stateList (a z : St) (hz : z ∈ stateList) (hnh : nonHomog z = true) :
    1 ≤ cost a z := by
  have := stateList_loc_pos z hz hnh
  unfold cost
  omega

/-- The empty-background data: excursions of weight `sz`, arcs to `O`. -/
theorem background_B : Background cost sz GoodS isB isO where
  disj := fun x h1 h2 => disj_BO x h1 h2
  bb_zero := fun a b ha hb => by
    have h := List.all_eq_true.mp (List.all_eq_true.mp chk_bbB a (mem_bStates_of_isB a ha))
      b (mem_bStates_of_isB b hb)
    simpa using h
  ω_zero := fun a ha => by
    have h := List.all_eq_true.mp chk_sz a (mem_bStates_of_isB a ha)
    simpa using h
  pos := fun a b hb hnb hob =>
    pos_of_stateList a b hb (nonHomog_of_not b hnb hob)
  exc := fun m b c hb hc hne hm hpc => by
    have hmem : ∀ z ∈ m, z ∈ stateList ∧ nonHomog z = true := fun z hz =>
      ⟨(hm z hz).1, nonHomog_of_not z (hm z hz).2.1 (hm z hz).2.2⟩
    have hlen : m.length ≤ 4 := by
      have := count_bound cost (fun z => z ∈ stateList ∧ nonHomog z = true)
        (fun a z hz => pos_of_stateList a z hz.1 hz.2) b m c hmem
      omega
    exact excRoot_sound sz bStates bStates chk_excE b (mem_bStates_of_isB b hb) m hne hmem hlen
      c (mem_bStates_of_isB c hc) hpc
  arc_BO := fun m b c hb hc hm => by
    have hmem : ∀ z ∈ m, z ∈ stateList ∧ nonHomog z = true := fun z hz =>
      ⟨(hm z hz).1, nonHomog_of_not z (hm z hz).2.1 (hm z hz).2.2⟩
    by_cases hlen : m.length ≤ 3
    · exact arcRoot_sound oStates bStates chk_arcBO b (mem_bStates_of_isB b hb) m hmem hlen
        c (mem_oStates_of_isO c hc)
    · have := count_bound cost (fun z => z ∈ stateList ∧ nonHomog z = true)
        (fun a z hz => pos_of_stateList a z hz.1 hz.2) b m c hmem
      omega
  arc_OB := fun m b c hb hc hm => by
    have hmem : ∀ z ∈ m, z ∈ stateList ∧ nonHomog z = true := fun z hz =>
      ⟨(hm z hz).1, nonHomog_of_not z (hm z hz).2.1 (hm z hz).2.2⟩
    by_cases hlen : m.length ≤ 3
    · exact arcRoot_sound bStates oStates chk_arcOB b (mem_oStates_of_isO b hb) m hmem hlen
        c (mem_bStates_of_isB c hc)
    · have := count_bound cost (fun z => z ∈ stateList ∧ nonHomog z = true)
        (fun a z hz => pos_of_stateList a z hz.1 hz.2) b m c hmem
      omega

/-- The full-background data: excursions of complement weight `csz`. -/
theorem background_O : Background cost csz GoodS isO isB where
  disj := fun x h1 h2 => disj_BO x h2 h1
  bb_zero := fun a b ha hb => by
    have h := List.all_eq_true.mp (List.all_eq_true.mp chk_bbO a (mem_oStates_of_isO a ha))
      b (mem_oStates_of_isO b hb)
    simpa using h
  ω_zero := fun a ha => by
    have h := List.all_eq_true.mp chk_csz a (mem_oStates_of_isO a ha)
    simpa using h
  pos := fun a b hb hnb hob =>
    pos_of_stateList a b hb (nonHomog_of_not b hob hnb)
  exc := fun m b c hb hc hne hm hpc => by
    have hmem : ∀ z ∈ m, z ∈ stateList ∧ nonHomog z = true := fun z hz =>
      ⟨(hm z hz).1, nonHomog_of_not z (hm z hz).2.2 (hm z hz).2.1⟩
    have hlen : m.length ≤ 4 := by
      have := count_bound cost (fun z => z ∈ stateList ∧ nonHomog z = true)
        (fun a z hz => pos_of_stateList a z hz.1 hz.2) b m c hmem
      omega
    exact excRoot_sound csz oStates oStates chk_excO b (mem_oStates_of_isO b hb) m hne hmem hlen
      c (mem_oStates_of_isO c hc) hpc
  arc_BO := fun m b c hb hc hm => by
    have hmem : ∀ z ∈ m, z ∈ stateList ∧ nonHomog z = true := fun z hz =>
      ⟨(hm z hz).1, nonHomog_of_not z (hm z hz).2.2 (hm z hz).2.1⟩
    by_cases hlen : m.length ≤ 3
    · exact arcRoot_sound bStates oStates chk_arcOB b (mem_oStates_of_isO b hb) m hmem hlen
        c (mem_bStates_of_isB c hc)
    · have := count_bound cost (fun z => z ∈ stateList ∧ nonHomog z = true)
        (fun a z hz => pos_of_stateList a z hz.1 hz.2) b m c hmem
      omega
  arc_OB := fun m b c hb hc hm => by
    have hmem : ∀ z ∈ m, z ∈ stateList ∧ nonHomog z = true := fun z hz =>
      ⟨(hm z hz).1, nonHomog_of_not z (hm z hz).2.2 (hm z hz).2.1⟩
    by_cases hlen : m.length ≤ 3
    · exact arcRoot_sound oStates bStates chk_arcBO b (mem_bStates_of_isB b hb) m hmem hlen
        c (mem_oStates_of_isO c hc)
    · have := count_bound cost (fun z => z ∈ stateList ∧ nonHomog z = true)
        (fun a z hz => pos_of_stateList a z hz.1 hz.2) b m c hmem
      omega

/-- The closed-word dichotomy for the checked automaton: a cyclic word of at
least five columns and cost at most four has a small shore or a small
complement shore. -/
theorem closed_word_small (w : List St) (hG : ∀ x ∈ w, x ∈ stateList)
    (hlen : 5 ≤ w.length) (hcc : cyc cost w ≤ 4) :
    ((∃ b ∈ w, isB b) ∧ ∀ x ∈ w, ¬ isO x) ∧ sumW sz w ≤ 2 ∨
      ((∃ o ∈ w, isO o) ∧ ∀ x ∈ w, ¬ isB x) ∧ sumW csz w ≤ 2 :=
  closed_word_dichotomy cost sz csz GoodS isB isO background_B background_O w hG hlen hcc

end CC5MixedAutomaton
end SnarkBounds
