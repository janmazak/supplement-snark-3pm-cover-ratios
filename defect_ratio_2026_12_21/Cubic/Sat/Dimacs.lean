module

public import Cubic.Sat.AllSat
public import Mathlib.Tactic.Sat.FromLRAT
public meta import Mathlib.Tactic.Sat.FromLRAT

@[expose] public section

open Lean Elab Term
open Mathlib.Tactic.Sat

/-!
# DIMACS numbering for finite edge CNFs

`lrat_proof` consumes DIMACS variable numbers while `Cubic.Sat` names variables
by graph edges. `VariableMap` records an explicit bijection between edge
variables and the declared DIMACS variables. `toDimacs` accepts ordered literal
rows, so the exact list written for CaDiCaL is also the list used to construct
the Lean-side Mathlib SAT formula.
-/

namespace Cubic.Sat

/-- A variant of Mathlib's `lrat_proof` command that gives stable public names
to the parsed SAT context and its LRAT proof. Mathlib currently creates these
as private declarations with generated suffixes, which are awkward to refer to
from a graph-semantics bridge. The aliases are ordinary safe declarations;
the kernel checks the context and proof values when they are added. -/
syntax "lrat_proof_with_aux " ident ppSpace term:max ppSpace term:max : command

elab "lrat_proof_with_aux " n:ident ppSpace cnf:term:max ppSpace lrat:term:max : command => do
  let name := (← getCurrNamespace) ++ n.getId
  Command.liftTermElabM do
    let cnf ← unsafe evalTerm String (Lean.mkConst ``String) cnf
    let lrat ← unsafe evalTerm String (Lean.mkConst ``String) lrat
    let (nvars, ctx, ctx', proof) ← fromLRATAux cnf lrat name
    let ctxName := name ++ `ctx
    let proofName := name ++ `proof
    addDecl (Declaration.defnDecl {
      name := ctxName
      levelParams := []
      type := Lean.mkConst ``Sat.Fmla
      value := ctx
      hints := ReducibilityHints.regular 0
      safety := DefinitionSafety.safe
    }) (forceExpose := true)
    let stableCtx := Lean.mkConst ctxName
    addDecl (Declaration.thmDecl {
      name := proofName
      levelParams := []
      type := Lean.mkApp2 (Lean.mkConst ``Sat.Fmla.proof) stableCtx
        (Lean.mkConst ``Sat.Clause.nil)
      value := proof
    })
    let (type, value) := buildReify ctx ctx' proof nvars
    addDecl (Declaration.thmDecl {
      name
      levelParams := []
      type
      value
    })

variable {E : Type*} [DecidableEq E]

/-- Explicit bijective numbering of finite object variables. DIMACS uses
one-based numbers; the corresponding Mathlib `Sat` atom is zero-based. -/
structure VariableMap (E : Type*) [DecidableEq E] where
  numVars : Nat
  index : E → Nat
  index_lt : ∀ e, index e < numVars
  index_injective : ∀ ⦃e f⦄, index e = index f → e = f
  index_surjective : ∀ i, i < numVars → ∃ e, index e = i

/-- Build a DIMACS map from an explicit order of all object variables. In a
multipole application the order ranges over `M.Edge`, including dangling
edges; a selected dangling edge remains one Boolean variable. -/
def VariableMap.ofList (order : List E) (hnodup : order.Nodup)
    (hcomplete : ∀ e, e ∈ order) : VariableMap E where
  numVars := order.length
  index := order.idxOf
  index_lt e := List.idxOf_lt_length_of_mem (hcomplete e)
  index_injective := by
    intro e f h
    exact (List.idxOf_inj (hcomplete e)).mp h
  index_surjective i hi := by
    exact ⟨order[i], hnodup.idxOf_getElem i hi⟩

/-- Extend an edge valuation to Mathlib's natural-number valuation, using the
unique edge at each declared variable number and `False` elsewhere. -/
noncomputable def valuationOf (m : VariableMap E) (selected : E → Prop) :
    _root_.Sat.Valuation := by
  classical
  exact fun i => if hi : ∃ e, m.index e = i then selected (Classical.choose hi) else False

private theorem valuationOf_index (m : VariableMap E) (selected : E → Prop)
    (e : E) : valuationOf m selected (m.index e) = selected e := by
  classical
  unfold valuationOf
  have hi : ∃ f, m.index f = m.index e := ⟨e, rfl⟩
  simp only [dite_eq_left hi]
  congr 1
  exact m.index_injective (Classical.choose_spec hi)

/-- Map an edge literal to Mathlib's zero-based SAT atom. -/
noncomputable def toSatLiteral (m : VariableMap E) : Literal E → _root_.Sat.Literal
  | .pos e => _root_.Sat.Literal.pos (m.index e)
  | .neg e => _root_.Sat.Literal.neg (m.index e)

/-- A row is satisfied when one of its signed edge variables is true. -/
def RowSatisfies (selected : E → Prop) (row : List (Literal E)) : Prop :=
  ∃ l ∈ row, l.holds selected

/-- An ordered list of clauses, written as ordered lists of edge literals. -/
def RowsSatisfy (selected : E → Prop) (rows : List (List (Literal E))) : Prop :=
  ∀ row ∈ rows, RowSatisfies selected row

/-- The Mathlib formula represented by the ordered literal rows. -/
noncomputable def toSatFmlaRows (m : VariableMap E) (rows : List (List (Literal E))) :
    _root_.Sat.Fmla := rows.map fun row => row.map (toSatLiteral m)

private theorem satisfiesSatList_iff {m : VariableMap E}
    {v : _root_.Sat.Valuation} {selected : E → Prop}
    (hmap : ∀ e, v (m.index e) = selected e) (ls : List (Literal E)) :
    v.satisfies (ls.map (toSatLiteral m)) ↔ RowSatisfies selected ls := by
  induction ls with
  | nil => simp [RowSatisfies, _root_.Sat.Valuation.satisfies]
  | cons l ls ih =>
      cases l with
      | pos e =>
          simp only [List.map_cons, toSatLiteral, _root_.Sat.Valuation.satisfies,
            _root_.Sat.Valuation.neg, Literal.holds, RowSatisfies]
          rw [ih, hmap e]
          by_cases he : selected e
          · simp [he]
          · simp [he]
            rfl
      | neg e =>
          simp only [List.map_cons, toSatLiteral, _root_.Sat.Valuation.satisfies,
            _root_.Sat.Valuation.neg, Literal.holds, RowSatisfies]
          rw [ih, hmap e]
          by_cases he : selected e
          · simp [he]
            rfl
          · simp [he]

/-- The Mathlib formula and the ordered edge rows have exactly the same
models under the given variable map. -/
theorem satisfies_toSatFmlaRows_iff (m : VariableMap E)
    (rows : List (List (Literal E))) (selected : E → Prop) :
    (valuationOf m selected).satisfies_fmla (toSatFmlaRows m rows) ↔
      RowsSatisfy selected rows := by
  classical
  constructor
  · intro h row hrow
    apply (satisfiesSatList_iff (fun e => valuationOf_index m selected e) row).mp
    exact h.prop (row.map (toSatLiteral m))
      (List.mem_map.mpr ⟨row, hrow, rfl⟩)
  · intro h
    refine ⟨?_⟩
    intro clause hclause
    obtain ⟨row, hrow, rfl⟩ := List.mem_map.mp hclause
    exact (satisfiesSatList_iff (fun e => valuationOf_index m selected e) row).mpr
      (h row hrow)

/-- An explicit DIMACS row list represents a finite edge CNF when its rows
cover every formula clause and contain no other clauses. Repeated literals or
rows are harmless for satisfaction and are allowed by this relation. -/
def RowsRepresent (rows : List (List (Literal E))) (F : CNF E) : Prop :=
  (∀ row ∈ rows, row.toFinset ∈ F) ∧
  (∀ c ∈ F, ∃ row ∈ rows, row.toFinset = c)

/-- An explicit row list satisfies exactly when the CNF it represents is satisfied. -/
theorem rowsSatisfy_iff_cnf (selected : E → Prop)
    (rows : List (List (Literal E))) (F : CNF E)
    (hrows : RowsRepresent rows F) :
    RowsSatisfy selected rows ↔ CNF.Satisfies selected F := by
  constructor
  · intro h c hc
    obtain ⟨row, hr, heq⟩ := hrows.2 c hc
    subst c
    rcases h row hr with ⟨l, hl, hsat⟩
    exact ⟨l, List.mem_toFinset.mpr hl, hsat⟩
  · intro h row hr
    have hc : row.toFinset ∈ F := hrows.1 row hr
    rcases h row.toFinset hc with ⟨l, hl, hsat⟩
    exact ⟨l, List.mem_toFinset.mp hl, hsat⟩

/-- Convert an object literal to its signed one-based DIMACS integer. -/
def dimacsInt (m : VariableMap E) : Literal E → Int
  | .pos e => Int.ofNat (m.index e + 1)
  | .neg e => -(Int.ofNat (m.index e + 1))

/-- The ordered signed-integer rows represented by a literal-row list. -/
def dimacsRows (m : VariableMap E) (rows : List (List (Literal E))) :
    List (List Int) := rows.map fun row => row.map (dimacsInt m)

/-- A blocking clause emitted in an explicit object-variable order. This is
useful for AllSAT rows on multipoles: include each edge in `scope` once in
`order`, even when that edge has a dangling semiedge end. -/
def orderedBlockRow (order : List E) (scope row : Finset E) : List (Literal E) :=
  (order.filter fun e => e ∈ scope).map fun e =>
    if e ∈ row then Literal.neg e else Literal.pos e

/-- The ordered DIMACS blocker has the same clause-set meaning as the shared
scoped blocker, provided the explicit order covers its scope. -/
theorem orderedBlockRow_toFinset (order : List E) (scope row : Finset E)
    (hcover : ∀ e ∈ scope, e ∈ order) :
    (orderedBlockRow order scope row).toFinset = blockRowClause scope row := by
  classical
  ext l
  cases l with
  | pos e =>
      simp only [orderedBlockRow, List.mem_toFinset, List.mem_map,
        List.mem_filter, blockRowClause, Finset.mem_image]
      constructor
      · rintro ⟨a, ⟨_, haScope⟩, hEq⟩
        exact ⟨a, of_decide_eq_true haScope, hEq⟩
      · rintro ⟨a, haScope, hEq⟩
        exact ⟨a, ⟨hcover a haScope, by simp [haScope]⟩, hEq⟩
  | neg e =>
      simp only [orderedBlockRow, List.mem_toFinset, List.mem_map,
        List.mem_filter, blockRowClause, Finset.mem_image]
      constructor
      · rintro ⟨a, ⟨_, haScope⟩, hEq⟩
        exact ⟨a, of_decide_eq_true haScope, hEq⟩
      · rintro ⟨a, haScope, hEq⟩
        exact ⟨a, ⟨hcover a haScope, by simp [haScope]⟩, hEq⟩

/-- Executable serializer in the whitespace format accepted by Mathlib's
`lrat_proof` macro. Preserve `rows` beside the generated file. -/
def toDimacs (m : VariableMap E) (rows : List (List (Literal E))) : String :=
  let ints := dimacsRows m rows
  "p cnf " ++ toString m.numVars ++ " " ++ toString ints.length ++ "\n" ++
    String.intercalate "\n" (ints.map fun row =>
      String.intercalate " " (row.map toString) ++ (if row.isEmpty then "" else " ") ++ "0")

/-- The DIMACS rows have one line per input row. -/
theorem dimacsRows_length (m : VariableMap E) (rows : List (List (Literal E))) :
    (dimacsRows m rows).length = rows.length := by
  simp [dimacsRows]

/-- A literal is written as its signed DIMACS number under the variable map. -/
theorem dimacsRows_literal_number (m : VariableMap E) (l : Literal E) :
    dimacsInt m l = match toSatLiteral m l with
      | _root_.Sat.Literal.pos n => Int.ofNat (n + 1)
      | _root_.Sat.Literal.neg n => -(Int.ofNat (n + 1)) := by
  cases l <;> rfl

/-- Mathlib-valuation UNSAT for the translated ordered rows implies UNSAT of
their edge-variable semantics. -/
theorem unsat_of_toSatFmlaRows (m : VariableMap E)
    (rows : List (List (Literal E)))
    (hUnsat : ∀ v : _root_.Sat.Valuation,
      ¬ v.satisfies_fmla (toSatFmlaRows m rows)) :
    ∀ selected : E → Prop, ¬ RowsSatisfy selected rows := by
  intro selected hs
  exact hUnsat (valuationOf m selected)
    ((satisfies_toSatFmlaRows_iff m rows selected).mpr hs)

/-- Transfer Mathlib's checked LRAT refutation to the represented edge CNF.
`hctx` is the kernel-checked link from the exact parsed LRAT context to the
ordered rows passed to the serializer. -/
theorem unsat_of_lratProof (m : VariableMap E)
    (rows : List (List (Literal E))) (F : CNF E)
    (hrows : RowsRepresent rows F)
    (ctx : _root_.Sat.Fmla) (hctx : ctx = toSatFmlaRows m rows)
    (hProof : _root_.Sat.Fmla.proof ctx []) :
    ∀ selected : E → Prop, ¬ CNF.Satisfies selected F := by
  intro selected hsat
  have hUnsatRows : ¬ RowsSatisfy selected rows := by
    intro hrow
    have hUnsatVal : ∀ v : _root_.Sat.Valuation,
        ¬ v.satisfies_fmla (toSatFmlaRows m rows) := by
      intro v hv
      have hvctx : v.satisfies_fmla ctx := by simpa [hctx] using hv
      exact hProof v hvctx
    exact (unsat_of_toSatFmlaRows m rows hUnsatVal selected) hrow
  exact hUnsatRows ((rowsSatisfy_iff_cnf selected rows F hrows).mpr hsat)

/-- An LRAT proof for the explicitly serialized blocked formula implies the
projected row-coverage statement from `AllSat`. -/
theorem rows_cover_of_lratProof (m : VariableMap E)
    (base : CNF E) (scope : Finset E) (rows : Finset (Finset E))
    (formulaRows : List (List (Literal E)))
    (hrows : RowsRepresent formulaRows (base ∪ blockRows scope rows))
    (ctx : _root_.Sat.Fmla) (hctx : ctx = toSatFmlaRows m formulaRows)
    (hProof : _root_.Sat.Fmla.proof ctx []) :
    ∀ selected : E → Prop, CNF.Satisfies selected base →
      ∃ row ∈ rows, AgreesOn selected scope row := by
  intro selected hbase
  classical
  apply satisfying_base_agrees_with_row base scope rows ?_ selected hbase
  intro assignment hblocked
  have hrowsSat := (rowsSatisfy_iff_cnf assignment formulaRows
    (base ∪ blockRows scope rows) hrows).mpr hblocked
  exact unsat_of_lratProof m formulaRows
    (base ∪ blockRows scope rows) hrows ctx hctx hProof assignment
    ((rowsSatisfy_iff_cnf assignment formulaRows
      (base ∪ blockRows scope rows) hrows).mp hrowsSat)

end Cubic.Sat
