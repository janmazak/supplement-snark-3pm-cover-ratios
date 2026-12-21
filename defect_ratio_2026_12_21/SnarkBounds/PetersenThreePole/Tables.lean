module

public import SnarkBounds.MaskReflection

@[expose] public section


/-!
# Tables and block assembly for the Petersen 3-pole mask checks

The definitions shared by `SnarkBounds.PetersenThreePole` and by its bitmask checks
(`PetersenThreePole.MaskBlocksPole`, `PetersenThreePole.MaskBlocksCapped`). The bitmask
checks import this module only, not the Petersen matching layer.

`mask_of_blocks` assembles a statement over all masks `m < N` from per-block statements
for blocks of 32 consecutive masks, so that each `decide +kernel` declaration stays small.
-/

namespace SnarkBounds

/-- The terminal numbered by `j` in the Petersen 3-pole. -/
def poleTerminal (j : Fin 3) : Fin 9 :=
  if j = 0 then 0 else if j = 1 then 3 else 4

/-- Neighbour table of the Petersen 3-pole, for kernel-cheap checks. -/
def petersenAdjTbl (i j : Fin 9) : Bool :=
  ([[1, 5], [0, 2, 6], [1, 3, 7], [2, 8], [6, 7], [0, 8, 7], [1, 4, 8], [2, 5, 4],
    [3, 6, 5]].getD i.val []).contains j.val

/-- The three vertices of the Petersen 3-pole incident with its deleted
vertex. -/
def petersenPoleTerminals : Finset (Fin 9) := {0, 3, 4}

def liftFin9 (u : Fin 9) : Fin 10 := Fin.castLE (by omega) u

/-- Neighbour lists of the capped Petersen graph on `Fin 10`: the Petersen
3-pole table with the deleted vertex `9` joined to the terminals `0, 3, 4`. -/
def cappedNbrs : List (List Nat) :=
  [[1, 5, 9], [0, 2, 6], [1, 3, 7], [2, 8, 9], [6, 7, 9], [0, 8, 7],
    [1, 4, 8], [2, 5, 4], [3, 6, 5], [0, 3, 4]]

def cappedAdjTbl (i j : Fin 10) : Bool :=
  (cappedNbrs.getD i.val []).contains j.val

def liftFinset9 (Y : Finset (Fin 9)) : Finset (Fin 10) :=
  Y.map ⟨liftFin9, by
    intro u v huv
    apply Fin.ext
    have hval : (liftFin9 u).val = (liftFin9 v).val :=
      congrArg (fun z : Fin 10 => z.val) huv
    exact hval⟩

def cappedPoleShore (Y : Finset (Fin 9)) (deletedOnShore : Bool) : Finset (Fin 10) :=
  if deletedOnShore then insert 9 (liftFinset9 Y) else liftFinset9 Y

/-- Assembly of a statement over all masks `m < N` from `n` blocks of 32 masks: the block
`k` covers the masks `32 * k ≤ m < 32 * k + 32`. -/
theorem mask_of_blocks {N n : ℕ} {Q : ℕ → Prop} (hN : N = 32 * n)
    (h : ∀ k, k < n → ∀ m, m < N → 32 * k ≤ m → m < 32 * k + 32 → Q m) :
    ∀ m, m < N → Q m := by
  intro m hm
  subst hN
  exact h (m / 32) (by omega) m hm (by omega) (by omega)

end SnarkBounds
