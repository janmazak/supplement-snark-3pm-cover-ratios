module

public import SnarkBounds.CC5TransferTables

@[expose] public section


/-!
# Exact incidence of the table rows `111 .. 145`

One block of the closed row check: every table row with index in `[111, 146)` satisfies the pole
validity predicate (exact incidence at internal vertices, terminal agreement). The blocks are
separate modules so that each kernel check stays below the memory limit.
-/

namespace SnarkBounds

private theorem d5lValidLoopAll (bits : UInt64) (mask : UInt32)
    (l : List (Fin 25)) :
    (Id.run do
      for v in l do
        let deg := vertexDegreeInMatching v bits
        let expected :=
          match terminalBitPos v with
          | some pos =>
            if (mask >>> pos.val.toUInt32) &&& (1 : UInt32) == (1 : UInt32) then 0 else 1
          | none => 1
        if deg != expected then
          return false
      return true)
    = l.all (fun v => !(vertexDegreeInMatching v bits !=
        (match terminalBitPos v with
        | some pos =>
          if (mask >>> pos.val.toUInt32) &&& (1 : UInt32) == (1 : UInt32) then 0 else 1
        | none => 1))) := by
  induction l with
  | nil => rfl
  | cons a as ih =>
    simp only [List.forIn_cons, List.all_cons]
    by_cases h : ((vertexDegreeInMatching a bits !=
      (match terminalBitPos a with
      | some pos =>
        if (mask >>> pos.val.toUInt32) &&& (1 : UInt32) == (1 : UInt32) then 0 else 1
      | none => 1)) = true)
    · simp only [ite_eq_left h, pure_bind]
      simp only [h, Bool.not_true, Bool.false_and]
      rfl
    · simp only [ite_eq_right h, pure_bind] at ih ⊢
      have hc : (vertexDegreeInMatching a bits !=
        (match terminalBitPos a with
        | some pos =>
          if (mask >>> pos.val.toUInt32) &&& (1 : UInt32) == (1 : UInt32) then 0 else 1
        | none => 1)) = false := Bool.eq_false_of_ne_true h
      rw [ih, hc, Bool.not_false, Bool.true_and]

private theorem isDPoleMatchingValid_all (bits : UInt64) (mask : UInt32) :
    isDPoleMatchingValid bits mask =
      (List.finRange 25).all (fun v => !(vertexDegreeInMatching v bits !=
        (match terminalBitPos v with
        | some pos =>
          if (mask >>> pos.val.toUInt32) &&& (1 : UInt32) == (1 : UInt32) then 0 else 1
        | none => 1))) := by
  unfold isDPoleMatchingValid
  exact d5lValidLoopAll bits mask _

set_option maxHeartbeats 1000000 in
theorem d5lRowValidBlock3 (i : Fin 146) (h1 : 111 ≤ i.val) (h2 : i.val < 146) :
    isDPoleMatchingValid (certMatchingEdgeBits.getD i.val 0)
      (certMatchingMasks.getD i.val 0) = true := by
  have hall : ∀ j : Fin 146, 111 ≤ j.val → j.val < 146 →
      isDPoleMatchingValid (certMatchingEdgeBits.getD j.val 0)
        (certMatchingMasks.getD j.val 0) = true := by
    intro j hj1 hj2
    rw [isDPoleMatchingValid_all]
    fin_cases j
    all_goals
      first
      | (norm_num at hj1 hj2; done)
      | (simp only [vertexDegreeInMatching, Std.Legacy.Range.forIn_eq_forIn_range', bind_pure];
          decide +kernel)
  exact hall i h1 h2

end SnarkBounds
