import SnarkBounds.DefectRatio.CC6CutLRAT.Common

/-!
# Integer-row mirror of the CC6 cut CNF

`iCutRows n ends owners closed` is a computable list of DIMACS integer rows with the same
structure as `cc6CutRows`: each Clause-level definition of `Cubic.Sat.Spec` used by the cut CNF is
mirrored by its DIMACS image. `map_cutRows` proves once, generically, that the mirror is the DIMACS
view of `cc6CutRows`, so no Clause object is ever evaluated by the kernel.
-/

namespace SnarkBounds.DefectRatio.CC6CutLRAT

open SnarkBounds.DefectRatio Cubic.Sat.Spec

/-- DIMACS row of a literal list. -/
def iClause (ls : List (Nat × Bool)) : List Int := ls.map dimacsLit

theorem dimacsRow_ofLiterals (ls : List (Nat × Bool)) :
    dimacsRow (Std.Sat.CNF.Clause.ofLiterals ls) = iClause ls := by
  unfold dimacsRow iClause
  rw [Std.Sat.CNF.Clause.literals_ofLiterals]

theorem dimacsRow_empty : dimacsRow Std.Sat.CNF.Clause.empty = [] := by
  unfold dimacsRow
  rw [Std.Sat.CNF.Clause.literals_empty]
  rfl

/-- XOR definition rows. -/
def iXor (p q r : Nat) : List (List Int) :=
  [iClause [(p, true), (q, true), (r, false)], iClause [(p, true), (q, false), (r, true)],
   iClause [(p, false), (q, true), (r, true)], iClause [(p, false), (q, false), (r, false)]]

theorem map_xor (p q r : Nat) :
    (xorDefinitionClauses p q r).map dimacsRow = iXor p q r := by
  simp [xorDefinitionClauses, iXor, dimacsRow_ofLiterals]

/-- Mirror of `atMostKSinzCounterRow`. -/
def iSinzCounterRow (xs : List Nat) (p : Bool) (k base i : Nat) : List (List Int) :=
  [iClause [(xs.getD i 0, !p), (base + i * k + 0, true)]] ++
  (List.range' 1 (k - 1)).map (fun j : Nat =>
    iClause [(xs.getD i 0, !p), (base + (i - 1) * k + (j - 1), false), (base + i * k + j, true)]) ++
  (List.range k).map (fun j : Nat =>
    iClause [(base + (i - 1) * k + j, false), (base + i * k + j, true)]) ++
  [iClause [(xs.getD i 0, !p), (base + (i - 1) * k + (k - 1), false)]]

theorem map_sinzCounterRow (xs : List Nat) (p : Bool) (k base i : Nat) :
    (atMostKSinzCounterRow xs p k base i).map dimacsRow = iSinzCounterRow xs p k base i := by
  simp [atMostKSinzCounterRow, iSinzCounterRow, dimacsRow_ofLiterals, positiveLiteral,
    negativeLiteral, List.map_append, List.map_map, Function.comp_def]

/-- Mirror of `atMostKSinzClauses`. -/
def iSinzClauses (xs : List Nat) (p : Bool) (k base : Nat) : List (List Int) :=
  [iClause [(xs.getD 0 0, !p), (base + 0 * k + 0, true)]] ++
  (List.range' 1 (k - 1)).map (fun j : Nat => iClause [(base + 0 * k + j, false)]) ++
  (List.range' 1 (xs.length - 2)).flatMap (iSinzCounterRow xs p k base) ++
  [iClause [(xs.getD (xs.length - 1) 0, !p), (base + (xs.length - 2) * k + (k - 1), false)]]

theorem map_sinzClauses (xs : List Nat) (p : Bool) (k base : Nat) :
    (atMostKSinzClauses xs p k base).map dimacsRow = iSinzClauses xs p k base := by
  simp [atMostKSinzClauses, iSinzClauses, dimacsRow_ofLiterals, positiveLiteral,
    negativeLiteral, List.map_append, List.map_map, List.map_flatMap, Function.comp_def,
    map_sinzCounterRow]

/-- Mirror of `atMostLiteralPositionClauses` (pure list helper `choosePositionSubsets` reused). -/
def iPosition (lits : List (Nat × Bool)) (k : Nat) : List (List Int) :=
  (choosePositionSubsets (k + 1) lits).map fun S : List (Nat × Bool) =>
    iClause (S.map fun l => (l.1, !l.2))

theorem map_position (lits : List (Nat × Bool)) (k : Nat) :
    (atMostLiteralPositionClauses lits k).map dimacsRow = iPosition lits k := by
  simp [atMostLiteralPositionClauses, iPosition, dimacsRow_ofLiterals, List.map_map,
    Function.comp_def]

/-- Mirror of `atMostKLiteralClauses`. -/
def iAtMostKLiteralRows (thr : Nat) (xs : List Nat) (p : Bool) (k base : Nat) :
    List (List Int) :=
  if xs.length ≤ thr then iPosition (xs.map fun x => (x, p)) k
  else if k = 0 then xs.map (fun x => iClause [(x, !p)])
  else if xs.length ≤ k then []
  else iSinzClauses xs p k base

theorem map_atMostKLiteral (thr : Nat) (xs : List Nat) (p : Bool) (k base : Nat) :
    (atMostKLiteralClauses thr xs p k base).map dimacsRow =
      iAtMostKLiteralRows thr xs p k base := by
  unfold atMostKLiteralClauses iAtMostKLiteralRows
  split_ifs
  · exact map_position _ _
  · simp [dimacsRow_ofLiterals, List.map_map, Function.comp_def]
  · rfl
  · exact map_sinzClauses _ _ _ _

/-- Mirror of `atLeastKLiteralClauses`. -/
def iAtLeastKLiteralRows (thr : Nat) (xs : List Nat) (k base : Nat) : List (List Int) :=
  if xs.length < k then [[]]
  else if k = 0 then []
  else iAtMostKLiteralRows thr xs false (xs.length - k) base

theorem map_atLeastKLiteral (thr : Nat) (xs : List Nat) (k base : Nat) :
    (atLeastKLiteralClauses thr xs k base).map dimacsRow =
      iAtLeastKLiteralRows thr xs k base := by
  unfold atLeastKLiteralClauses iAtLeastKLiteralRows
  split_ifs
  · simp [dimacsRow_empty]
  · rfl
  · exact map_atMostKLiteral _ _ _ _ _

/-- Mirror of `cc6CutXorRows`. -/
def iCutXorRows (n : Nat) (ends : List (Fin n × Fin n)) : List (List Int) :=
  (List.range ends.length).flatMap fun i =>
    match ends[i]? with
    | none => []
    | some e => iXor e.1.val e.2.val (n + i)

theorem map_cutXorRows (n : Nat) (ends : List (Fin n × Fin n)) :
    (cc6CutXorRows n ends).map dimacsRow = iCutXorRows n ends := by
  unfold cc6CutXorRows iCutXorRows
  simp only [List.map_flatMap]
  congr 1
  funext i
  cases ends[i]? with
  | none => rfl
  | some e => simp [map_xor]

/-- Mirror of `cc6CutRows`: XOR rows, boundary counter, shore counter, and (for closures) the
complement counter, with the counter bases of `cc6CutRows`. -/
def iCutRows (n : Nat) (ends : List (Fin n × Fin n)) (owners : List (Fin n)) (closed : Bool) :
    List (List Int) :=
  iCutXorRows n ends ++
    iAtMostKLiteralRows 8 (cc6CutBoundaryInputs n ends owners) true 5 (n + ends.length) ++
    iAtLeastKLiteralRows 8 (List.range n) 6 (cc6CutAfterBoundary n ends owners) ++
    (if closed then
      iAtMostKLiteralRows 8 (List.range n) true (n - 6) (cc6CutAfterShore n ends owners)
    else [])

theorem dimacsRows_eq_iCutRows (n : Nat) (ends : List (Fin n × Fin n)) (owners : List (Fin n))
    (closed : Bool) : dimacsRows n ends owners closed = iCutRows n ends owners closed := by
  unfold dimacsRows cc6CutRows iCutRows
  cases closed
  · simp [List.map_append, map_cutXorRows, cc6CutBoundaryRows, cc6CutShoreRows,
      map_atMostKLiteral, map_atLeastKLiteral]
  · simp [List.map_append, map_cutXorRows, cc6CutBoundaryRows, cc6CutShoreRows,
      map_atMostKLiteral, map_atLeastKLiteral]

end SnarkBounds.DefectRatio.CC6CutLRAT
