module

public import SnarkBounds.MacroGraphProperties
public import SnarkBounds.AlternatingWordOne

@[expose] public section


namespace SnarkBounds

lemma alternatingWord_eq_macroWord (n : Nat) :
    (alternatingWord n : Fin (2 * n) → ColumnKind) =
      (fun i => macroWord n 0 1 ⟨i.val, by dsimp [macroColumnCount]; omega⟩) := by
  ext ⟨i, hi⟩
  dsimp [alternatingWord, macroWord, macroColumnCount]
  have h_lt : i < 2 * 1 * n := by omega
  simp [h_lt]

/-- Replacing a word by an equal word gives the identity graph
isomorphism after dependent transport. -/
def circularWordGraphIsoOfEq {n : Nat} [NeZero n]
    {W W' : Fin n → ColumnKind} (h : W = W') :
    circularWordGraph W ≃g circularWordGraph W' := by
  subst W'
  exact SimpleGraph.Iso.refl

/-- Reindex a circular word along an equality of its lengths. -/
def circularWordGraphIsoOfFinEq {n m : Nat} [NeZero n] [NeZero m]
    (h : n = m) (W : Fin m → ColumnKind) :
    circularWordGraph (fun i : Fin n => W (Fin.cast h i)) ≃g
      circularWordGraph W := by
  subst m
  exact SimpleGraph.Iso.refl

theorem alternatingWordGraph_cubic (n : Nat) (hn : 0 < n) :
    IsCubic (alternatingWordGraph n hn) := by
  by_cases h1 : n = 1
  · subst n
    have hproof : hn = (by decide : 0 < 1) := Subsingleton.elim _ _
    subst hn
    exact alternatingWordGraph_one_cubic
  · let : NeZero (2 * n) := ⟨by omega⟩
    simpa [alternatingWordGraph] using
      circularWordGraph_cubic (alternatingWord n) (by omega)

theorem alternatingWordGraph_cyclicallyExactlyThree (n : Nat) (hn : 2 ≤ n) (hn_pos : 0 < n) :
    CyclicallyExactlyThree (alternatingWordGraph n hn_pos) := by
  let : NeZero (2 * n) := ⟨by omega⟩
  have hN : 0 < macroColumnCount n 0 1 := by
    dsimp [macroColumnCount]
    omega
  let : NeZero (macroColumnCount n 0 1) := ⟨Nat.ne_of_gt hN⟩
  have hm := macroWordGraph_cyclicallyExactlyThree n 0 1 hn_pos (by decide) hN
    (by dsimp [macroColumnCount]; omega)
  let W' : Fin (2 * n) → ColumnKind :=
    fun i => macroWord n 0 1 ⟨i.val, by dsimp [macroColumnCount]; omega⟩
  have hcount : 2 * n = macroColumnCount n 0 1 := by
    dsimp [macroColumnCount]
    omega
  have hWcast : W' = fun i : Fin (2 * n) =>
      macroWord n 0 1 (Fin.cast hcount i) := by
    funext i
    congr 1
  have hidx : circularWordGraph W' ≃g circularWordGraph (macroWord n 0 1) :=
    (circularWordGraphIsoOfEq hWcast).trans
      (circularWordGraphIsoOfFinEq hcount (macroWord n 0 1))
  have hsource : CyclicallyExactlyThree (circularWordGraph W') := by
    exact cyclicallyExactlyThree_of_iso hidx.symm (by
      simpa [macroWordGraph] using hm)
  have hiso : circularWordGraph (alternatingWord n) ≃g circularWordGraph W' :=
    circularWordGraphIsoOfEq
      (by simpa [W'] using alternatingWord_eq_macroWord n)
  simpa [alternatingWordGraph] using
    cyclicallyExactlyThree_of_iso hiso.symm hsource


end SnarkBounds
