module

@[expose] public section

/-!
# Neutral-column transition certificate for the CC5 dilution

Pure finite certificate (no graph, no matchings) for the neutral five-pole
column of `thm:cc5interval`.  For a realizable neutral column with exact
uncovered charged count `c`, incoming 12-bit lane state `s` and outgoing
lane state `t`:

  `0 <= 2 * c + potLookup s - potLookup t`.

Side data: a side of a neutral column is a matching of the seven-vertex
neutral pole (eight internal edges `edgeEnds 0 .. 7`, terminals
`u,v,w,x,y = 1,2,3,4,0`), recorded as an 8-bit row (bit `k` = edge `k`
used).  Its exposure mask has bit `u=0, v=1, w=2, x=3, y=4` set iff the
terminal is not covered internally.  A column is a pair of side triples
(one row per matching `M0, M1, M2`) whose `w` exposures agree per matching.

Only columns with at most two uncovered internal edges are checked: the
packed potential takes values in `[-5, 0]`, so a column with `c >= 3`
satisfies the inequality automatically.  The side-triple lists below are
the valid triples with at most two uncovered internal edges, grouped by
`w` pattern; `smallByW_eq` ties them to `validTriples`.
-/

namespace SnarkBounds

namespace CC5NeutralCert

/-- Endpoints of the eight internal edges of the neutral pole. -/
def edgeEnds : Nat → Nat × Nat
  | 0 => (0, 1) | 1 => (0, 5) | 2 => (1, 6) | 3 => (2, 4)
  | 4 => (2, 5) | 5 => (3, 5) | 6 => (3, 6) | _ => (4, 6)

/-- Bit `k` of a row, as a natural number in `{0, 1}`. -/
def bitAt (n k : Nat) : Nat := (n >>> k) % 2

theorem bitAt_lt (n k : Nat) : bitAt n k < 2 := Nat.mod_lt _ (by decide)

/-- Number of used edges in a row. -/
def popc (n : Nat) : Nat :=
  (List.range 8).foldl (fun acc k => acc + bitAt n k) 0

/-- Internal degree of local vertex `v` in the row `r`. -/
def degOf (r v : Nat) : Nat :=
  (List.range 8).foldl (fun acc k =>
    if bitAt r k == 1 && ((edgeEnds k).1 == v || (edgeEnds k).2 == v)
    then acc + 1 else acc) 0

/-- A row is a side matching: nonterminals `5, 6` are covered exactly once,
every other vertex at most once. -/
def rowValid (r : Nat) : Bool :=
  (List.range 7).all fun v =>
    if v == 5 || v == 6 then degOf r v == 1 else degOf r v ≤ 1

/-- The valid side rows (there are fourteen). -/
def rowsList : List Nat := (List.range 256).filter rowValid

/-- Exposure mask, bit `u=0, v=1, w=2, x=3, y=4`: set iff the terminal has no
internal matching edge (so it is matched externally). -/
def expo (r : Nat) : Nat :=
  (if degOf r 1 == 0 then 1 else 0) + (if degOf r 2 == 0 then 2 else 0) +
  (if degOf r 3 == 0 then 4 else 0) + (if degOf r 4 == 0 then 8 else 0) +
  (if degOf r 0 == 0 then 16 else 0)

/-- Packed boundary potential: state `s` lies in chunk `s / 256` at byte
`s % 256`, storing `certTransferPotential[s] + 128`. -/
def potChunk0 : Nat := 0x80807f7e807d7c7c807e7d7d807f7e7d807f7e807d7d7c7d7e7e7d7e7f7e7d7f7f7e7f807c7c7d7e7d7d7e7f7e7d7e807e8080807c7d7e807d7e7f807d7f8080807d7c7c8080807f807f7e7d80807e7e7d7d7c7d80807f807f7e7d7f80807e807c7c7d7e807f80807e7d7e807e7e80807c7d7e807f8080807d7f80807e808080807e7d7d807f7e7d8080807f807e7e7d7e7e7d7e7f7e7d7f80807f807e7f7d7e7d7d7e7f7e7d7e80807f80807e7d7f807d7e7f807d7f80807f8080807d7e8080807f7e7d80807e7e807e7e7d808080807f7e7d7f80807e807e7f7d7e808080807e7d7e807e7e80807e7d7f80808080807d7f80807e8080807d7e808080808080

def potChunk1 : Nat := 0x807d7f7f807b7d7c807c7e7d807c7e7e7d807f7e7b7d7c7c7c7e7d7d7c7f7e7d7f7f807f7d7c807d7e7d807e7e7e807e7f7e7f807c7c7d7e7d7d7e7f7e7d7e80807b7d7c807e8080807c7e7e807e807e7b7d7c7c7e80807f7c7f7e7d7e807e7e7d7c807d808080807e7e807e807e80807c7c7d7e807f80807e7d7e807e7e8080807c7e7d807c7e7e807e8080807d7f7e7c7e7d7d7c7f7e7d7e80807f7d7e7e7d7e7d807e7e7e807e808080807f7e807f7d7d7e7f7e7d7e80807f80807e7d7f80807c7e7e807e807e807d7f7e808080807c7f7e7d7e807e7e7d7e7e7d808080807e7e807e807e80807f7e807f808080807e7d7e807e7e80807e7d7f8080808080

def potChunk2 : Nat := 0x807f7d80807d7b7d807e7c7e807e7c7f7f80807f7d807d7d7e807e7e7e807f7e7d807f7e7b7d7c7c7c7e7d7d7c7f7e7d807f7e807d7d7c7d7e7e7d7e7f7e7d7f807d7b7d80807e80807e7c7f80807e807d807d7d808080807e807f7e808080807b7d7c7c7e80807f7c7f7e7d7e807e7e7d7d7c7d80807f807f7e7d7f80807e80807e7c7e807e7c7f80807e80807f7d7e7e807e7e7e807f7e808080807f807e7f7c7e7d7d7c7f7e7d7e80807f7d7e7e7d7e7e7d7e7f7e7d7f80807f807e7f7d7e807e7c7f80807e80807f7d7e808080807e807f7e808080807f807e7f808080807c7f7e7d7e807e7e7d7e7e7d808080807f7e7d7f80807e807e7f7d7e80808080

def potChunk3 : Nat := 0x80808080808080808080808080808080807f7d80807d7b7d807e7c7e807e7c7f807d7f7f807b7d7c807c7e7d807c7e7e80807f7e807d7c7c807e7d7d807f7e7d80808080808080808080808080808080807d7b7d80807e80807e7c7f80807e80807b7d7c807e8080807c7e7e807e807e807d7c7c8080807f807f7e7d80807e7e80808080808080808080808080808080807e7c7e807e7c7f80807e80807f7d7e807c7e7d807c7e7e807e8080807d7f7e807e7d7d807f7e7d8080807f807e7e7d80808080808080808080808080808080807e7c7f80807e80807f7d7e80808080807c7e7e807e807e807d7f7e80808080807f7e7d80807e7e807e7e7d80808080

def potChunk4 : Nat := 0x8080808080807f7e807f7e7d807e7d7d80808080807f7e807f7e7d7f7e7e7d7e808080807f7e7f807e7d7e807d7d7e7f808080807e8080807d7f80807d7e7f8080807f7e807d7c7c807e7d7d807f7e7d807f7e807d7d7c7d7e7e7d7e7f7e7d7f7f7e7f807c7c7d7e7d7d7e7f7e7d7e807e8080807c7d7e807d7e7f807d7f8080807f7e7d807e7d7d808080808080807f7f7e7d7f7e7e7d7e8080808080807f807e7d7e807d7d7e7f80808080807f80807d7f80807d7e7f80808080807f808080807e7d7d807f7e7d8080807f807e7e7d7e7e7d7e7f7e7d7f80807f807e7f7d7e7d7d7e7f7e7d7e80807f80807e7d7f807d7e7f807d7f80807f8080807d7e8080

def potChunk5 : Nat := 0x80808080807d7f7f807c7e7e807c7e7d808080807d807f7e7c7f7e7d7c7e7d7d808080807f7f807f7e7e807e7e7d807e808080807f7e7f807e7d7e807d7d7e7f807d7f7f807b7d7c807c7e7d807c7e7e7d807f7e7b7d7c7c7c7e7d7d7c7f7e7d7f7f807f7d7c807d7e7d807e7e7e807e7f7e7f807c7c7d7e7d7d7e7f7e7d7e80807c7e7e807c7e7d80808080807e80807c7f7e7d7c7e7d7d808080807e80807f7e7e807e7e7d807e80808080808080807e7d7e807d7d7e7f80808080807f8080807c7e7d807c7e7e807e8080807d7f7e7c7e7d7d7c7f7e7d7e80807f7d7e7e7d7e7d807e7e7e807e808080807f7e807f7d7d7e7f7e7d7e80807f80807e7d7f80

def potChunk6 : Nat := 0x80808080807f7d80807e7c7f807e7c7e808080807f80807f7e807f7e7e807e7e808080807d807f7e7c7f7e7d7c7e7d7d80808080807f7e807f7e7d7f7e7e7d7e807f7d80807d7b7d807e7c7e807e7c7f7f80807f7d807d7d7e807e7e7e807f7e7d807f7e7b7d7c7c7c7e7d7d7c7f7e7d807f7e807d7d7c7d7e7e7d7e7f7e7d7f807e7c7f807e7c7e8080808080807e807e807f7e7e807e7e80808080808080807c7f7e7d7c7e7d7d808080807e80807f7f7e7d7f7e7e7d7e8080808080807f80807e7c7e807e7c7f80807e80807f7d7e7e807e7e7e807f7e808080807f807e7f7c7e7d7d7c7f7e7d7e80807f7d7e7e7d7e7e7d7e7f7e7d7f80807f807e7f7d7e

def potChunk7 : Nat := 0x8080808080808080808080808080808080808080807f7d80807e7c7f807e7c7e80808080807d7f7f807c7e7e807c7e7d8080808080807f7e807f7e7d807e7d7d80808080808080808080808080808080807f7d80807d7b7d807e7c7e807e7c7f807d7f7f807b7d7c807c7e7d807c7e7e80807f7e807d7c7c807e7d7d807f7e7d80808080808080808080808080808080807e7c7f807e7c7e8080808080807e80807c7e7e807c7e7d80808080807e8080807f7e7d807e7d7d808080808080807f80808080808080808080808080808080807e7c7e807e7c7f80807e80807f7d7e807c7e7d807c7e7e807e8080807d7f7e807e7d7d807f7e7d8080807f807e7e7d

def potChunk8 : Nat := 0x80808080807f7e7d80807f7e807d7c7c808080807f7e7d7f807f7e807d7d7c7d808080807e7d7e807f7e7f807c7c7d7e808080807d7f80807e8080807c7d7e80807f7e7d80808080807d7c7c8080807f7f7e7d7f808080807d7d7c7d80807f807e7d7e80808080807c7c7d7e807f80807d7f8080808080807c7d7e807f80808080807f7e807d7c7c807e7d7d807f7e7d807f7e807d7d7c7d7e7e7d7e7f7e7d7f7f7e7f807c7c7d7e7d7d7e7f7e7d7e807e8080807c7d7e807d7e7f807d7f8080807d7c7c8080807f807f7e7d80807e7e7d7d7c7d80807f807f7e7d7f80807e807c7c7d7e807f80807e7d7e807e7e80807c7d7e807f8080807d7f80807e808080

def potChunk9 : Nat := 0x80808080807c7e7e807d7f7f807b7d7c808080807c7f7e7d7d807f7e7b7d7c7c808080807e7e807e7f7f807f7d7c807d808080807e7d7e807f7e7f807c7c7d7e807c7e7e80808080807b7d7c807e80807c7f7e7d808080807b7d7c7c7e80807f7e7e807e808080807d7c807d808080807e7d7e80808080807c7c7d7e807f8080807d7f7f807b7d7c807c7e7d807c7e7e7d807f7e7b7d7c7c7c7e7d7d7c7f7e7d7f7f807f7d7c807d7e7d807e7e7e807e7f7e7f807c7c7d7e7d7d7e7f7e7d7e80807b7d7c807e8080807c7e7e807e807e7b7d7c7c7e80807f7c7f7e7d7e807e7e7d7c807d808080807e7e807e807e80807c7c7d7e807f80807e7d7e807e7e8080

def potChunk10 : Nat := 0x80808080807e7c7f807f7d80807d7b7d808080807e807f7e7f80807f7d807d7d808080807c7f7e7d7d807f7e7b7d7c7c808080807f7e7d7f807f7e807d7d7c7d807e7c7f80808080807d7b7d80807e807e807f7e808080807d807d7d808080807c7f7e7d808080807b7d7c7c7e80807f7f7e7d7f808080807d7d7c7d80807f80807f7d80807d7b7d807e7c7e807e7c7f7f80807f7d807d7d7e807e7e7e807f7e7d807f7e7b7d7c7c7c7e7d7d7c7f7e7d807f7e807d7d7c7d7e7e7d7e7f7e7d7f807d7b7d80807e80807e7c7f80807e807d807d7d808080807e807f7e808080807b7d7c7c7e80807f7c7f7e7d7e807e7e7d7d7c7d80807f807f7e7d7f80807e80

def potChunk11 : Nat := 0x8080808080808080808080808080808080808080807e7c7f807f7d80807d7b7d80808080807c7e7e807d7f7f807b7d7c80808080807f7e7d80807f7e807d7c7c80808080808080808080808080808080807e7c7f80808080807d7b7d80807e80807c7e7e80808080807b7d7c807e8080807f7e7d80808080807d7c7c8080807f80808080808080808080808080808080807f7d80807d7b7d807e7c7e807e7c7f807d7f7f807b7d7c807c7e7d807c7e7e80807f7e807d7c7c807e7d7d807f7e7d80808080808080808080808080808080807d7b7d80807e80807e7c7f80807e80807b7d7c807e8080807c7e7e807e807e807d7c7c8080807f807f7e7d80807e7e

def potChunk12 : Nat := 0x80808080808080808080808080807f7e808080808080808080808080807f7e808080808080808080808080807f7e7f808080808080808080808080807e80808080808080807f7e7d80807f7e807d7c7c808080807f7e7d7f807f7e807d7d7c7d808080807e7d7e807f7e7f807c7c7d7e808080807d7f80807e8080807c7d7e808080808080807f7e807f7e7d807e7d7d80808080807f7e807f7e7d7f7e7e7d7e808080807f7e7f807e7d7e807d7d7e7f808080807e8080807d7f80807d7e7f8080807f7e807d7c7c807e7d7d807f7e7d807f7e807d7d7c7d7e7e7d7e7f7e7d7f7f7e7f807c7c7d7e7d7d7e7f7e7d7e807e8080807c7d7e807d7e7f807d7f8080

def potChunk13 : Nat := 0x808080808080808080808080807d7f7f8080808080808080808080807d807f7e8080808080808080808080807f7f807f8080808080808080808080807f7e7f8080808080807c7e7e807d7f7f807b7d7c808080807c7f7e7d7d807f7e7b7d7c7c808080807e7e807e7f7f807f7d7c807d808080807e7d7e807f7e7f807c7c7d7e80808080807d7f7f807c7e7e807c7e7d808080807d807f7e7c7f7e7d7c7e7d7d808080807f7f807f7e7e807e7e7d807e808080807f7e7f807e7d7e807d7d7e7f807d7f7f807b7d7c807c7e7d807c7e7e7d807f7e7b7d7c7c7c7e7d7d7c7f7e7d7f7f807f7d7c807d7e7d807e7e7e807e7f7e7f807c7c7d7e7d7d7e7f7e7d7e80

def potChunk14 : Nat := 0x808080808080808080808080807f7d808080808080808080808080807f80807f8080808080808080808080807d807f7e808080808080808080808080807f7e8080808080807e7c7f807f7d80807d7b7d808080807e807f7e7f80807f7d807d7d808080807c7f7e7d7d807f7e7b7d7c7c808080807f7e7d7f807f7e807d7d7c7d80808080807f7d80807e7c7f807e7c7e808080807f80807f7e807f7e7e807e7e808080807d807f7e7c7f7e7d7c7e7d7d80808080807f7e807f7e7d7f7e7e7d7e807f7d80807d7b7d807e7c7e807e7c7f7f80807f7d807d7d7e807e7e7e807f7e7d807f7e7b7d7c7c7c7e7d7d7c7f7e7d807f7e807d7d7c7d7e7e7d7e7f7e7d7f

def potChunk15 : Nat := 0x80808080808080808080808080808080808080808080808080808080807f7d80808080808080808080808080807d7f7f80808080808080808080808080807f7e8080808080808080808080808080808080808080807e7c7f807f7d80807d7b7d80808080807c7e7e807d7f7f807b7d7c80808080807f7e7d80807f7e807d7c7c8080808080808080808080808080808080808080807f7d80807e7c7f807e7c7e80808080807d7f7f807c7e7e807c7e7d8080808080807f7e807f7e7d807e7d7d80808080808080808080808080808080807f7d80807d7b7d807e7c7e807e7c7f807d7f7f807b7d7c807c7e7d807c7e7e80807f7e807d7c7c807e7d7d807f7e7d

def potChunk (k : Nat) : Nat :=
  if k = 0 then potChunk0 else
  if k = 1 then potChunk1 else
  if k = 2 then potChunk2 else
  if k = 3 then potChunk3 else
  if k = 4 then potChunk4 else
  if k = 5 then potChunk5 else
  if k = 6 then potChunk6 else
  if k = 7 then potChunk7 else
  if k = 8 then potChunk8 else
  if k = 9 then potChunk9 else
  if k = 10 then potChunk10 else
  if k = 11 then potChunk11 else
  if k = 12 then potChunk12 else
  if k = 13 then potChunk13 else
  if k = 14 then potChunk14 else
  potChunk15

/-- Boundary potential of a 12-bit state, read from `potPacked`. -/
def potLookup (s : Nat) : Int :=
  (((potChunk (s / 256) >>> (8 * (s % 256))) % 256 : Nat) : Int) - 128

/-- A column side triple: the rows of matchings `M0, M1, M2`. -/
abbrev Triple := Nat × Nat × Nat

/-- All valid side triples. -/
def validTriples : List Triple :=
  rowsList.flatMap fun r0 => rowsList.flatMap fun r1 => rowsList.flatMap fun r2 =>
    if rowValid r0 && rowValid r1 && rowValid r2 then [(r0, r1, r2)] else []

/-- Uncovered internal edges of one side triple. -/
def sideUncov (a : Triple) : Nat :=
  8 - popc (a.1 ||| a.2.1 ||| a.2.2)

/-- `w` exposure bit of a row. -/
def wBit (r : Nat) : Nat := bitAt (expo r) 2

/-- The two sides expose `w` in the same matchings. -/
def wCons (a b : Triple) : Bool :=
  wBit a.1 == wBit b.1 && wBit a.2.1 == wBit b.2.1 && wBit a.2.2 == wBit b.2.2

/-- `w` pattern of a side triple (bit `m` = `w` exposure of matching `m`). -/
def wPat (a : Triple) : Nat := wBit a.1 + 2 * wBit a.2.1 + 4 * wBit a.2.2

/-- Incoming lane nibble of one matching, from its side-A row `ra` and side-B
row `rb`: bits `v_B, x_B, x_A, y_A` (lanes 0..3 of `inputLane4`). -/
def inNib (ra rb : Nat) : Nat :=
  bitAt (expo rb) 1 + 2 * bitAt (expo rb) 3 + 4 * bitAt (expo ra) 3 + 8 * bitAt (expo ra) 4

/-- Outgoing lane nibble of one matching: bits `u_A, v_A, y_B, u_B`
(lanes 0..3 of `outputLane4`). -/
def outNib (ra rb : Nat) : Nat :=
  bitAt (expo ra) 0 + 2 * bitAt (expo ra) 1 + 4 * bitAt (expo rb) 4 + 8 * bitAt (expo rb) 0

/-- Incoming 12-bit boundary state of the column. -/
def stIn (a b : Triple) : Nat :=
  inNib a.1 b.1 + 16 * inNib a.2.1 b.2.1 + 256 * inNib a.2.2 b.2.2

/-- Outgoing 12-bit boundary state of the column. -/
def stOut (a b : Triple) : Nat :=
  outNib a.1 b.1 + 16 * outNib a.2.1 b.2.1 + 256 * outNib a.2.2 b.2.2

/-- Uncovered charged edges of the column: internal edges of both sides, the
rung (uncovered iff no matching exposes `w`), and the outgoing lanes that no
matching covers. -/
def uncovCount (a b : Triple) : Nat :=
  sideUncov a + sideUncov b
    + (if wBit a.1 + wBit a.2.1 + wBit a.2.2 == 0 then 1 else 0)
    + (List.range 4).foldl (fun acc l =>
        if bitAt (outNib a.1 b.1) l == 0 && bitAt (outNib a.2.1 b.2.1) l == 0 &&
            bitAt (outNib a.2.2 b.2.2) l == 0
        then acc + 1 else acc) 0

/-- The inequality for one pair of side triples. -/
def cellOK (a b : Triple) : Bool :=
  !(wCons a b) ||
    decide (0 ≤ 2 * (uncovCount a b : Int) + potLookup (stIn a b) - potLookup (stOut a b))

/-- Side-triple lists with at most two uncovered internal edges, by `w` pattern. -/
def smallW0 : List Triple := [(36, 44, 81), (36, 66, 81), (36, 66, 161), (36, 74, 80), (36, 74, 81), (36, 74, 160), (36, 74, 161), (36, 80, 74), (36, 80, 161), (36, 81, 44), (36, 81, 66), (36, 81, 74), (36, 81, 160), (36, 81, 161), (36, 160, 74), (36, 160, 81), (36, 161, 66), (36, 161, 74), (36, 161, 80), (36, 161, 81), (44, 36, 81), (44, 44, 81), (44, 66, 80), (44, 66, 81), (44, 66, 160), (44, 66, 161), (44, 74, 80), (44, 74, 81), (44, 74, 160), (44, 74, 161), (44, 80, 66), (44, 80, 74), (44, 80, 81), (44, 80, 160), (44, 80, 161), (44, 81, 36), (44, 81, 44), (44, 81, 66), (44, 81, 74), (44, 81, 80), (44, 81, 81), (44, 81, 160), (44, 81, 161), (44, 160, 66), (44, 160, 74), (44, 160, 80), (44, 160, 81), (44, 161, 66), (44, 161, 74), (44, 161, 80), (44, 161, 81), (66, 36, 81), (66, 36, 161), (66, 44, 80), (66, 44, 81), (66, 44, 160), (66, 44, 161), (66, 74, 161), (66, 80, 44), (66, 80, 161), (66, 81, 36), (66, 81, 44), (66, 81, 160), (66, 81, 161), (66, 160, 44), (66, 160, 81), (66, 161, 36), (66, 161, 44), (66, 161, 74), (66, 161, 80), (66, 161, 81), (74, 36, 80), (74, 36, 81), (74, 36, 160), (74, 36, 161), (74, 44, 80), (74, 44, 81), (74, 44, 160), (74, 44, 161), (74, 66, 161), (74, 74, 161), (74, 80, 36), (74, 80, 44), (74, 80, 160), (74, 80, 161), (74, 81, 36), (74, 81, 44), (74, 81, 160), (74, 81, 161), (74, 160, 36), (74, 160, 44), (74, 160, 80), (74, 160, 81), (74, 160, 161), (74, 161, 36), (74, 161, 44), (74, 161, 66), (74, 161, 74), (74, 161, 80), (74, 161, 81), (74, 161, 160), (74, 161, 161), (80, 36, 74), (80, 36, 161), (80, 44, 66), (80, 44, 74), (80, 44, 81), (80, 44, 160), (80, 44, 161), (80, 66, 44), (80, 66, 161), (80, 74, 36), (80, 74, 44), (80, 74, 160), (80, 74, 161), (80, 81, 44), (80, 160, 44), (80, 160, 74), (80, 161, 36), (80, 161, 44), (80, 161, 66), (80, 161, 74), (81, 36, 44), (81, 36, 66), (81, 36, 74), (81, 36, 160), (81, 36, 161), (81, 44, 36), (81, 44, 44), (81, 44, 66), (81, 44, 74), (81, 44, 80), (81, 44, 81), (81, 44, 160), (81, 44, 161), (81, 66, 36), (81, 66, 44), (81, 66, 160), (81, 66, 161), (81, 74, 36), (81, 74, 44), (81, 74, 160), (81, 74, 161), (81, 80, 44), (81, 81, 44), (81, 160, 36), (81, 160, 44), (81, 160, 66), (81, 160, 74), (81, 161, 36), (81, 161, 44), (81, 161, 66), (81, 161, 74), (160, 36, 74), (160, 36, 81), (160, 44, 66), (160, 44, 74), (160, 44, 80), (160, 44, 81), (160, 66, 44), (160, 66, 81), (160, 74, 36), (160, 74, 44), (160, 74, 80), (160, 74, 81), (160, 74, 161), (160, 80, 44), (160, 80, 74), (160, 81, 36), (160, 81, 44), (160, 81, 66), (160, 81, 74), (160, 161, 74), (161, 36, 66), (161, 36, 74), (161, 36, 80), (161, 36, 81), (161, 44, 66), (161, 44, 74), (161, 44, 80), (161, 44, 81), (161, 66, 36), (161, 66, 44), (161, 66, 74), (161, 66, 80), (161, 66, 81), (161, 74, 36), (161, 74, 44), (161, 74, 66), (161, 74, 74), (161, 74, 80), (161, 74, 81), (161, 74, 160), (161, 74, 161), (161, 80, 36), (161, 80, 44), (161, 80, 66), (161, 80, 74), (161, 81, 36), (161, 81, 44), (161, 81, 66), (161, 81, 74), (161, 160, 74), (161, 161, 74)]
def smallW1 : List Triple := [(6, 36, 81), (6, 44, 80), (6, 44, 81), (6, 44, 161), (6, 66, 161), (6, 74, 81), (6, 74, 160), (6, 74, 161), (6, 80, 44), (6, 80, 160), (6, 80, 161), (6, 81, 36), (6, 81, 44), (6, 81, 74), (6, 81, 160), (6, 81, 161), (6, 160, 74), (6, 160, 80), (6, 160, 81), (6, 161, 44), (6, 161, 66), (6, 161, 74), (6, 161, 80), (6, 161, 81), (14, 36, 80), (14, 36, 81), (14, 36, 161), (14, 44, 80), (14, 44, 81), (14, 44, 161), (14, 66, 81), (14, 66, 160), (14, 66, 161), (14, 74, 81), (14, 74, 160), (14, 74, 161), (14, 80, 36), (14, 80, 44), (14, 80, 81), (14, 80, 160), (14, 80, 161), (14, 81, 36), (14, 81, 44), (14, 81, 66), (14, 81, 74), (14, 81, 80), (14, 81, 81), (14, 81, 160), (14, 81, 161), (14, 160, 66), (14, 160, 74), (14, 160, 80), (14, 160, 81), (14, 160, 161), (14, 161, 36), (14, 161, 44), (14, 161, 66), (14, 161, 74), (14, 161, 80), (14, 161, 81), (14, 161, 160), (14, 161, 161), (20, 36, 74), (20, 44, 66), (20, 44, 74), (20, 44, 81), (20, 44, 161), (20, 66, 44), (20, 66, 160), (20, 66, 161), (20, 74, 36), (20, 74, 44), (20, 74, 81), (20, 74, 160), (20, 74, 161), (20, 80, 161), (20, 81, 44), (20, 81, 74), (20, 81, 160), (20, 81, 161), (20, 160, 66), (20, 160, 74), (20, 160, 81), (20, 161, 44), (20, 161, 66), (20, 161, 74), (20, 161, 80), (20, 161, 81), (130, 36, 74), (130, 36, 80), (130, 36, 81), (130, 44, 66), (130, 44, 74), (130, 44, 80), (130, 44, 81), (130, 44, 161), (130, 66, 44), (130, 74, 36), (130, 74, 44), (130, 74, 81), (130, 74, 161), (130, 80, 36), (130, 80, 44), (130, 80, 161), (130, 81, 36), (130, 81, 44), (130, 81, 74), (130, 81, 160), (130, 81, 161), (130, 160, 81), (130, 161, 44), (130, 161, 74), (130, 161, 80), (130, 161, 81), (144, 36, 66), (144, 36, 74), (144, 36, 81), (144, 44, 66), (144, 44, 74), (144, 44, 80), (144, 44, 81), (144, 44, 161), (144, 66, 36), (144, 66, 44), (144, 66, 161), (144, 74, 36), (144, 74, 44), (144, 74, 81), (144, 74, 160), (144, 74, 161), (144, 80, 44), (144, 81, 36), (144, 81, 44), (144, 81, 74), (144, 160, 74), (144, 161, 44), (144, 161, 66), (144, 161, 74), (145, 36, 44), (145, 36, 66), (145, 36, 74), (145, 36, 80), (145, 36, 81), (145, 44, 36), (145, 44, 44), (145, 44, 66), (145, 44, 74), (145, 44, 80), (145, 44, 81), (145, 44, 160), (145, 44, 161), (145, 66, 36), (145, 66, 44), (145, 66, 74), (145, 66, 160), (145, 66, 161), (145, 74, 36), (145, 74, 44), (145, 74, 66), (145, 74, 74), (145, 74, 80), (145, 74, 81), (145, 74, 160), (145, 74, 161), (145, 80, 36), (145, 80, 44), (145, 80, 74), (145, 81, 36), (145, 81, 44), (145, 81, 74), (145, 160, 44), (145, 160, 66), (145, 160, 74), (145, 161, 44), (145, 161, 66), (145, 161, 74)]
def smallW2 : List Triple := [(36, 6, 81), (36, 14, 80), (36, 14, 81), (36, 14, 161), (36, 20, 74), (36, 130, 74), (36, 130, 80), (36, 130, 81), (36, 144, 66), (36, 144, 74), (36, 144, 81), (36, 145, 44), (36, 145, 66), (36, 145, 74), (36, 145, 80), (36, 145, 81), (44, 6, 80), (44, 6, 81), (44, 6, 161), (44, 14, 80), (44, 14, 81), (44, 14, 161), (44, 20, 66), (44, 20, 74), (44, 20, 81), (44, 20, 161), (44, 130, 66), (44, 130, 74), (44, 130, 80), (44, 130, 81), (44, 130, 161), (44, 144, 66), (44, 144, 74), (44, 144, 80), (44, 144, 81), (44, 144, 161), (44, 145, 36), (44, 145, 44), (44, 145, 66), (44, 145, 74), (44, 145, 80), (44, 145, 81), (44, 145, 160), (44, 145, 161), (66, 6, 161), (66, 14, 81), (66, 14, 160), (66, 14, 161), (66, 20, 44), (66, 20, 160), (66, 20, 161), (66, 130, 44), (66, 144, 36), (66, 144, 44), (66, 144, 161), (66, 145, 36), (66, 145, 44), (66, 145, 74), (66, 145, 160), (66, 145, 161), (74, 6, 81), (74, 6, 160), (74, 6, 161), (74, 14, 81), (74, 14, 160), (74, 14, 161), (74, 20, 36), (74, 20, 44), (74, 20, 81), (74, 20, 160), (74, 20, 161), (74, 130, 36), (74, 130, 44), (74, 130, 81), (74, 130, 161), (74, 144, 36), (74, 144, 44), (74, 144, 81), (74, 144, 160), (74, 144, 161), (74, 145, 36), (74, 145, 44), (74, 145, 66), (74, 145, 74), (74, 145, 80), (74, 145, 81), (74, 145, 160), (74, 145, 161), (80, 6, 44), (80, 6, 160), (80, 6, 161), (80, 14, 36), (80, 14, 44), (80, 14, 81), (80, 14, 160), (80, 14, 161), (80, 20, 161), (80, 130, 36), (80, 130, 44), (80, 130, 161), (80, 144, 44), (80, 145, 36), (80, 145, 44), (80, 145, 74), (81, 6, 36), (81, 6, 44), (81, 6, 74), (81, 6, 160), (81, 6, 161), (81, 14, 36), (81, 14, 44), (81, 14, 66), (81, 14, 74), (81, 14, 80), (81, 14, 81), (81, 14, 160), (81, 14, 161), (81, 20, 44), (81, 20, 74), (81, 20, 160), (81, 20, 161), (81, 130, 36), (81, 130, 44), (81, 130, 74), (81, 130, 160), (81, 130, 161), (81, 144, 36), (81, 144, 44), (81, 144, 74), (81, 145, 36), (81, 145, 44), (81, 145, 74), (160, 6, 74), (160, 6, 80), (160, 6, 81), (160, 14, 66), (160, 14, 74), (160, 14, 80), (160, 14, 81), (160, 14, 161), (160, 20, 66), (160, 20, 74), (160, 20, 81), (160, 130, 81), (160, 144, 74), (160, 145, 44), (160, 145, 66), (160, 145, 74), (161, 6, 44), (161, 6, 66), (161, 6, 74), (161, 6, 80), (161, 6, 81), (161, 14, 36), (161, 14, 44), (161, 14, 66), (161, 14, 74), (161, 14, 80), (161, 14, 81), (161, 14, 160), (161, 14, 161), (161, 20, 44), (161, 20, 66), (161, 20, 74), (161, 20, 80), (161, 20, 81), (161, 130, 44), (161, 130, 74), (161, 130, 80), (161, 130, 81), (161, 144, 44), (161, 144, 66), (161, 144, 74), (161, 145, 44), (161, 145, 66), (161, 145, 74)]
def smallW3 : List Triple := [(6, 14, 81), (6, 14, 161), (6, 20, 161), (6, 130, 81), (6, 144, 44), (6, 144, 74), (6, 144, 81), (6, 144, 161), (6, 145, 36), (6, 145, 44), (6, 145, 66), (6, 145, 74), (6, 145, 80), (6, 145, 81), (6, 145, 160), (6, 145, 161), (14, 6, 81), (14, 6, 161), (14, 14, 81), (14, 14, 161), (14, 20, 81), (14, 20, 160), (14, 20, 161), (14, 130, 80), (14, 130, 81), (14, 130, 161), (14, 144, 36), (14, 144, 44), (14, 144, 66), (14, 144, 74), (14, 144, 80), (14, 144, 81), (14, 144, 160), (14, 144, 161), (14, 145, 36), (14, 145, 44), (14, 145, 66), (14, 145, 74), (14, 145, 80), (14, 145, 81), (14, 145, 160), (14, 145, 161), (20, 6, 161), (20, 14, 81), (20, 14, 160), (20, 14, 161), (20, 130, 44), (20, 130, 74), (20, 130, 81), (20, 130, 161), (20, 144, 74), (20, 145, 44), (20, 145, 66), (20, 145, 74), (130, 6, 81), (130, 14, 80), (130, 14, 81), (130, 14, 161), (130, 20, 44), (130, 20, 74), (130, 20, 81), (130, 20, 161), (130, 144, 44), (130, 145, 36), (130, 145, 44), (130, 145, 74), (144, 6, 44), (144, 6, 74), (144, 6, 81), (144, 6, 161), (144, 14, 36), (144, 14, 44), (144, 14, 66), (144, 14, 74), (144, 14, 80), (144, 14, 81), (144, 14, 160), (144, 14, 161), (144, 20, 74), (144, 130, 44), (144, 145, 44), (144, 145, 74), (145, 6, 36), (145, 6, 44), (145, 6, 66), (145, 6, 74), (145, 6, 80), (145, 6, 81), (145, 6, 160), (145, 6, 161), (145, 14, 36), (145, 14, 44), (145, 14, 66), (145, 14, 74), (145, 14, 80), (145, 14, 81), (145, 14, 160), (145, 14, 161), (145, 20, 44), (145, 20, 66), (145, 20, 74), (145, 130, 36), (145, 130, 44), (145, 130, 74), (145, 144, 44), (145, 144, 74), (145, 145, 44), (145, 145, 74)]
def smallW4 : List Triple := [(36, 44, 145), (36, 66, 144), (36, 66, 145), (36, 74, 20), (36, 74, 130), (36, 74, 144), (36, 74, 145), (36, 80, 14), (36, 80, 130), (36, 80, 145), (36, 81, 6), (36, 81, 14), (36, 81, 130), (36, 81, 144), (36, 81, 145), (36, 161, 14), (44, 36, 145), (44, 44, 145), (44, 66, 20), (44, 66, 130), (44, 66, 144), (44, 66, 145), (44, 74, 20), (44, 74, 130), (44, 74, 144), (44, 74, 145), (44, 80, 6), (44, 80, 14), (44, 80, 130), (44, 80, 144), (44, 80, 145), (44, 81, 6), (44, 81, 14), (44, 81, 20), (44, 81, 130), (44, 81, 144), (44, 81, 145), (44, 160, 145), (44, 161, 6), (44, 161, 14), (44, 161, 20), (44, 161, 130), (44, 161, 144), (44, 161, 145), (66, 36, 144), (66, 36, 145), (66, 44, 20), (66, 44, 130), (66, 44, 144), (66, 44, 145), (66, 74, 145), (66, 81, 14), (66, 160, 14), (66, 160, 20), (66, 160, 145), (66, 161, 6), (66, 161, 14), (66, 161, 20), (66, 161, 144), (66, 161, 145), (74, 36, 20), (74, 36, 130), (74, 36, 144), (74, 36, 145), (74, 44, 20), (74, 44, 130), (74, 44, 144), (74, 44, 145), (74, 66, 145), (74, 74, 145), (74, 80, 145), (74, 81, 6), (74, 81, 14), (74, 81, 20), (74, 81, 130), (74, 81, 144), (74, 81, 145), (74, 160, 6), (74, 160, 14), (74, 160, 20), (74, 160, 144), (74, 160, 145), (74, 161, 6), (74, 161, 14), (74, 161, 20), (74, 161, 130), (74, 161, 144), (74, 161, 145), (80, 36, 14), (80, 36, 130), (80, 36, 145), (80, 44, 6), (80, 44, 14), (80, 44, 130), (80, 44, 144), (80, 44, 145), (80, 74, 145), (80, 81, 14), (80, 160, 6), (80, 160, 14), (80, 161, 6), (80, 161, 14), (80, 161, 20), (80, 161, 130), (81, 36, 6), (81, 36, 14), (81, 36, 130), (81, 36, 144), (81, 36, 145), (81, 44, 6), (81, 44, 14), (81, 44, 20), (81, 44, 130), (81, 44, 144), (81, 44, 145), (81, 66, 14), (81, 74, 6), (81, 74, 14), (81, 74, 20), (81, 74, 130), (81, 74, 144), (81, 74, 145), (81, 80, 14), (81, 81, 14), (81, 160, 6), (81, 160, 14), (81, 160, 20), (81, 160, 130), (81, 161, 6), (81, 161, 14), (81, 161, 20), (81, 161, 130), (160, 44, 145), (160, 66, 14), (160, 66, 20), (160, 66, 145), (160, 74, 6), (160, 74, 14), (160, 74, 20), (160, 74, 144), (160, 74, 145), (160, 80, 6), (160, 80, 14), (160, 81, 6), (160, 81, 14), (160, 81, 20), (160, 81, 130), (160, 161, 14), (161, 36, 14), (161, 44, 6), (161, 44, 14), (161, 44, 20), (161, 44, 130), (161, 44, 144), (161, 44, 145), (161, 66, 6), (161, 66, 14), (161, 66, 20), (161, 66, 144), (161, 66, 145), (161, 74, 6), (161, 74, 14), (161, 74, 20), (161, 74, 130), (161, 74, 144), (161, 74, 145), (161, 80, 6), (161, 80, 14), (161, 80, 20), (161, 80, 130), (161, 81, 6), (161, 81, 14), (161, 81, 20), (161, 81, 130), (161, 160, 14), (161, 161, 14)]
def smallW5 : List Triple := [(6, 36, 145), (6, 44, 144), (6, 44, 145), (6, 66, 145), (6, 74, 144), (6, 74, 145), (6, 80, 145), (6, 81, 14), (6, 81, 130), (6, 81, 144), (6, 81, 145), (6, 160, 145), (6, 161, 14), (6, 161, 20), (6, 161, 144), (6, 161, 145), (14, 36, 144), (14, 36, 145), (14, 44, 144), (14, 44, 145), (14, 66, 144), (14, 66, 145), (14, 74, 144), (14, 74, 145), (14, 80, 130), (14, 80, 144), (14, 80, 145), (14, 81, 6), (14, 81, 14), (14, 81, 20), (14, 81, 130), (14, 81, 144), (14, 81, 145), (14, 160, 20), (14, 160, 144), (14, 160, 145), (14, 161, 6), (14, 161, 14), (14, 161, 20), (14, 161, 130), (14, 161, 144), (14, 161, 145), (20, 44, 130), (20, 44, 145), (20, 66, 145), (20, 74, 130), (20, 74, 144), (20, 74, 145), (20, 81, 14), (20, 81, 130), (20, 160, 14), (20, 161, 6), (20, 161, 14), (20, 161, 130), (130, 36, 145), (130, 44, 20), (130, 44, 144), (130, 44, 145), (130, 74, 20), (130, 74, 145), (130, 80, 14), (130, 81, 6), (130, 81, 14), (130, 81, 20), (130, 161, 14), (130, 161, 20), (144, 36, 14), (144, 44, 6), (144, 44, 14), (144, 44, 130), (144, 44, 145), (144, 66, 14), (144, 74, 6), (144, 74, 14), (144, 74, 20), (144, 74, 145), (144, 80, 14), (144, 81, 6), (144, 81, 14), (144, 160, 14), (144, 161, 6), (144, 161, 14), (145, 36, 6), (145, 36, 14), (145, 36, 130), (145, 44, 6), (145, 44, 14), (145, 44, 20), (145, 44, 130), (145, 44, 144), (145, 44, 145), (145, 66, 6), (145, 66, 14), (145, 66, 20), (145, 74, 6), (145, 74, 14), (145, 74, 20), (145, 74, 130), (145, 74, 144), (145, 74, 145), (145, 80, 6), (145, 80, 14), (145, 81, 6), (145, 81, 14), (145, 160, 6), (145, 160, 14), (145, 161, 6), (145, 161, 14)]
def smallW6 : List Triple := [(36, 6, 145), (36, 14, 144), (36, 14, 145), (36, 130, 145), (36, 144, 14), (36, 145, 6), (36, 145, 14), (36, 145, 130), (44, 6, 144), (44, 6, 145), (44, 14, 144), (44, 14, 145), (44, 20, 130), (44, 20, 145), (44, 130, 20), (44, 130, 144), (44, 130, 145), (44, 144, 6), (44, 144, 14), (44, 144, 130), (44, 144, 145), (44, 145, 6), (44, 145, 14), (44, 145, 20), (44, 145, 130), (44, 145, 144), (44, 145, 145), (66, 6, 145), (66, 14, 144), (66, 14, 145), (66, 20, 145), (66, 144, 14), (66, 145, 6), (66, 145, 14), (66, 145, 20), (74, 6, 144), (74, 6, 145), (74, 14, 144), (74, 14, 145), (74, 20, 130), (74, 20, 144), (74, 20, 145), (74, 130, 20), (74, 130, 145), (74, 144, 6), (74, 144, 14), (74, 144, 20), (74, 144, 145), (74, 145, 6), (74, 145, 14), (74, 145, 20), (74, 145, 130), (74, 145, 144), (74, 145, 145), (80, 6, 145), (80, 14, 130), (80, 14, 144), (80, 14, 145), (80, 130, 14), (80, 144, 14), (80, 145, 6), (80, 145, 14), (81, 6, 14), (81, 6, 130), (81, 6, 144), (81, 6, 145), (81, 14, 6), (81, 14, 14), (81, 14, 20), (81, 14, 130), (81, 14, 144), (81, 14, 145), (81, 20, 14), (81, 20, 130), (81, 130, 6), (81, 130, 14), (81, 130, 20), (81, 144, 6), (81, 144, 14), (81, 145, 6), (81, 145, 14), (160, 6, 145), (160, 14, 20), (160, 14, 144), (160, 14, 145), (160, 20, 14), (160, 144, 14), (160, 145, 6), (160, 145, 14), (161, 6, 14), (161, 6, 20), (161, 6, 144), (161, 6, 145), (161, 14, 6), (161, 14, 14), (161, 14, 20), (161, 14, 130), (161, 14, 144), (161, 14, 145), (161, 20, 6), (161, 20, 14), (161, 20, 130), (161, 130, 14), (161, 130, 20), (161, 144, 6), (161, 144, 14), (161, 145, 6), (161, 145, 14)]
def smallW7 : List Triple := [(6, 14, 145), (6, 145, 14), (14, 6, 145), (14, 14, 145), (14, 20, 145), (14, 130, 145), (14, 144, 145), (14, 145, 6), (14, 145, 14), (14, 145, 20), (14, 145, 130), (14, 145, 144), (14, 145, 145), (20, 14, 145), (20, 145, 14), (130, 14, 145), (130, 145, 14), (144, 14, 145), (144, 145, 14), (145, 6, 14), (145, 14, 6), (145, 14, 14), (145, 14, 20), (145, 14, 130), (145, 14, 144), (145, 14, 145), (145, 20, 14), (145, 130, 14), (145, 144, 14), (145, 145, 14)]

def smallByW (p : Nat) : List Triple :=
  if p = 0 then smallW0 else
  if p = 1 then smallW1 else
  if p = 2 then smallW2 else
  if p = 3 then smallW3 else
  if p = 4 then smallW4 else
  if p = 5 then smallW5 else
  if p = 6 then smallW6 else
  if p = 7 then smallW7 else
  []

/-- Pairs with at most two uncovered internal edges (the other pairs are
handled by the range bound). -/
def pairsOK (A B : List Triple) : Bool :=
  A.all fun a => B.all fun b => decide (2 < sideUncov a + sideUncov b) || cellOK a b

/-- Pair check for one `w` pattern. -/
def checkP (p : Nat) : Bool := pairsOK (smallByW p) (smallByW p)

/-- The literal lists are exactly the filtered valid triples. -/
theorem smallByW_eq : ∀ p, p < 8 → smallByW p =
    validTriples.filter (fun a => decide (sideUncov a ≤ 2) && wPat a == p) := by
  decide +kernel

theorem checkP0_ok : checkP 0 = true := by
  decide +kernel

theorem checkP1_ok : checkP 1 = true := by
  decide +kernel

theorem checkP2_ok : checkP 2 = true := by
  decide +kernel

theorem checkP3_ok : checkP 3 = true := by
  decide +kernel

theorem checkP4_ok : checkP 4 = true := by
  decide +kernel

theorem checkP5_ok : checkP 5 = true := by
  decide +kernel

theorem checkP6_ok : checkP 6 = true := by
  decide +kernel

theorem checkP7_ok : checkP 7 = true := by
  decide +kernel

/-- Range of the packed potential on all 4096 states. -/
theorem potLookup_range_all :
    (List.range 4096).all (fun s => decide (-5 ≤ potLookup s ∧ potLookup s ≤ 0)) = true := by
  decide +kernel

theorem potLookup_range {s : Nat} (hs : s < 4096) :
    -5 ≤ potLookup s ∧ potLookup s ≤ 0 := by
  have h := List.all_eq_true.mp potLookup_range_all s (List.mem_range.mpr hs)
  simpa using h

theorem checkP_all (p : Nat) (hp : p < 8) : checkP p = true := by
  match p, hp with
  | 0, _ => exact checkP0_ok
  | 1, _ => exact checkP1_ok
  | 2, _ => exact checkP2_ok
  | 3, _ => exact checkP3_ok
  | 4, _ => exact checkP4_ok
  | 5, _ => exact checkP5_ok
  | 6, _ => exact checkP6_ok
  | 7, _ => exact checkP7_ok
  | k + 8, h => exact absurd h (by omega)

theorem inNib_lt (ra rb : Nat) : inNib ra rb < 16 := by
  unfold inNib
  have := bitAt_lt (expo rb) 1
  have := bitAt_lt (expo rb) 3
  have := bitAt_lt (expo ra) 3
  have := bitAt_lt (expo ra) 4
  omega

theorem outNib_lt (ra rb : Nat) : outNib ra rb < 16 := by
  unfold outNib
  have := bitAt_lt (expo ra) 0
  have := bitAt_lt (expo ra) 1
  have := bitAt_lt (expo rb) 4
  have := bitAt_lt (expo rb) 0
  omega

theorem stIn_lt (a b : Triple) : stIn a b < 4096 := by
  unfold stIn
  have := inNib_lt a.1 b.1
  have := inNib_lt a.2.1 b.2.1
  have := inNib_lt a.2.2 b.2.2
  omega

theorem stOut_lt (a b : Triple) : stOut a b < 4096 := by
  unfold stOut
  have := outNib_lt a.1 b.1
  have := outNib_lt a.2.1 b.2.1
  have := outNib_lt a.2.2 b.2.2
  omega

/-- Soundness on one pair of side triples with at most two uncovered internal
edges. -/
theorem cell_bound_small (a b : Triple) (ha : a ∈ validTriples) (hb : b ∈ validTriples)
    (hw : wCons a b = true) (hsmall : sideUncov a + sideUncov b ≤ 2) :
    0 ≤ 2 * (uncovCount a b : Int) + potLookup (stIn a b) - potLookup (stOut a b) := by
  have hwp : wPat b = wPat a := by
    unfold wCons at hw
    simp only [Bool.and_eq_true, beq_iff_eq] at hw
    unfold wPat
    omega
  have hpl : wPat a < 8 := by
    unfold wPat
    have := bitAt_lt (expo a.1) 2
    have := bitAt_lt (expo a.2.1) 2
    have := bitAt_lt (expo a.2.2) 2
    unfold wBit
    omega
  have hA : a ∈ smallByW (wPat a) := by
    rw [smallByW_eq _ hpl, List.mem_filter]
    have hsu : sideUncov a ≤ 2 := by omega
    exact ⟨ha, by simp [hsu]⟩
  have hB : b ∈ smallByW (wPat a) := by
    rw [smallByW_eq _ hpl, List.mem_filter]
    have hsu : sideUncov b ≤ 2 := by omega
    exact ⟨hb, by simp [hsu, hwp]⟩
  have hp := checkP_all (wPat a) hpl
  unfold checkP pairsOK at hp
  have hcell := List.all_eq_true.mp (List.all_eq_true.mp hp a hA) b hB
  rw [Bool.or_eq_true, decide_eq_true_eq] at hcell
  rcases hcell with h | h
  · omega
  · unfold cellOK at h
    rw [Bool.or_eq_true] at h
    rcases h with h | h
    · simp [hw] at h
    · exact of_decide_eq_true h

/-- Soundness for every pair of valid side triples with `w` agreement. -/
theorem cell_bound (a b : Triple) (ha : a ∈ validTriples) (hb : b ∈ validTriples)
    (hw : wCons a b = true) :
    0 ≤ 2 * (uncovCount a b : Int) + potLookup (stIn a b) - potLookup (stOut a b) := by
  by_cases hsmall : sideUncov a + sideUncov b ≤ 2
  · exact cell_bound_small a b ha hb hw hsmall
  · have hU : sideUncov a + sideUncov b ≤ uncovCount a b := by
      unfold uncovCount; omega
    have hs := potLookup_range (stIn_lt a b)
    have ht := potLookup_range (stOut_lt a b)
    have : (3 : Int) ≤ (uncovCount a b : Int) := by omega
    omega

theorem mem_rowsList (r : Nat) : r ∈ rowsList ↔ r < 256 ∧ rowValid r = true := by
  unfold rowsList
  simp [List.mem_filter, List.mem_range]

/-- Every triple of valid rows (each below `256`) is a valid side triple. -/
theorem mem_validTriples_of (r0 r1 r2 : Nat)
    (h0 : r0 < 256 ∧ rowValid r0 = true) (h1 : r1 < 256 ∧ rowValid r1 = true)
    (h2 : r2 < 256 ∧ rowValid r2 = true) : (r0, r1, r2) ∈ validTriples := by
  unfold validTriples
  refine List.mem_flatMap.2 ⟨r0, (mem_rowsList _).2 h0, ?_⟩
  refine List.mem_flatMap.2 ⟨r1, (mem_rowsList _).2 h1, ?_⟩
  refine List.mem_flatMap.2 ⟨r2, (mem_rowsList _).2 h2, ?_⟩
  simp [h0.2, h1.2, h2.2]

end CC5NeutralCert

end SnarkBounds
