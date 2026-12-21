module

public import Mathlib.Tactic.Sat.FromLRAT
public meta import Mathlib.Tactic.Sat.FromLRAT

@[expose] public section

/-!
# Chunked LRAT refutations

Mathlib's `lrat_proof` builds one proof term for the whole LRAT file, so its elaboration memory
grows with the whole trace. This module checks an LRAT refutation in several Lean modules
("chunks"); each chunk module elaborates only its own steps.

## Scheme

* `lrat_formula_dimacs T "rows.cnf"` declares `T : Sat.Fmla`, a balanced tree of `Fmla.and` nodes
  whose leaves are the clauses of a DIMACS file (plain text or `.gz`), parsed at elaboration time.
  The LRAT input clause with one-based id `i` is clause `i - 1` of the file. It also declares the
  span `T.span : FamilySpan` (offset `0`, all clauses).
* `lrat_formula_range F "rows.cnf" off count` declares a named family `F`: the clauses at zero-based
  positions `off ..< off + count` of the file, with the span `F.span`.
* `lrat_formula_eq F rows` declares `F.eq : F = dimacsFmla rows`, checked by the kernel with
  `Eq.refl`. It identifies a family (or a whole file) with a Lean list of integer rows, for example a
  list computed by a Lean function. Only this declaration needs the Lean rows; chunk modules never
  evaluate them. Each family is identified in its own module, so the kernel check costs memory in
  proportion to that family alone.
* `lrat_formula_join T "rows.cnf" F₁ … Fₖ` declares `T = F₁ ∧ … ∧ Fₖ` as the right-nested `Fmla.and`
  chain of families, and `T.eq : T = dimacsFmla (R₁ ++ (R₂ ++ … ++ Rₖ))`, where `Rᵢ` are the rows of
  `Fᵢ.eq`. The join checks that the spans are consecutive and cover the whole file. Its proof is the
  generic lemma `fmla_and_eq`, so no row list is evaluated.
* `lrat_chunk_module Root T "rows.cnf" "file.chk.gz"` elaborates one chunk, independently of every
  other chunk. The chunk file is plain text, one record per line; lines starting with `c` are comments:
  * `e i lits 0`: a clause cited from an earlier chunk, given by its literals. The chunk declares
    the cited clauses, in record order, as the hypothesis `Root.hyp : Sat.Fmla`;
  * `a i lits 0 hints 0`: an LRAT addition, declared as the theorem `Root.lem_i :
    Fmla.proof (Fmla.and T Root.hyp) (clause of i)`, checked by Mathlib's `buildProofStep`.
  LRAT deletions are not needed: ids are never reused, so keeping clauses is sound.
  An addition of the empty clause produces `Root.refute : Fmla.proof (Fmla.and T Root.hyp) []`.
* Input clause proofs are produced lazily by projections along the tree, so a chunk costs time
  and memory in proportion to the input clauses it cites, not to the whole formula.

Composition: a valuation satisfying `T` and every hypothesis of a chunk satisfies its additions, so a
composition module chains the chunks in order (`satisfies_fmla_cons`, `satisfies_fmla_and_iff`) and
ends with `proof_nil_of_hyp`, which gives `T.proof []` from the last chunk's refutation.

`not_dimacs_rows_of_proof` is the semantic transfer: if `T.proof []` and `T = dimacsFmla rows`,
no valuation satisfies every row. Composition over chunks is by constant reference: the refutation
constant of the last chunk is the global refutation.

`tools/lrat_chunks/split_lrat.py` splits a text LRAT file into chunk files and writes the Lean
chunk modules with their exact imports.
-/

open Lean Elab Meta Command

namespace Cubic.Sat.ChunkedLrat

/-- The Mathlib formula of DIMACS rows: the integer `k` is the literal `Sat.Literal.ofInt k`,
so input id `i` of an LRAT file (one-based) is the `i`-th row. -/
noncomputable def dimacsFmla (rows : List (List Int)) : _root_.Sat.Fmla :=
  rows.map fun row => row.map _root_.Sat.Literal.ofInt

/-- A DIMACS row is satisfied by a Mathlib valuation when some literal of it is not falsified. -/
def DimacsRowSat (v : _root_.Sat.Valuation) (row : List Int) : Prop :=
  ∃ l ∈ row, ¬ _root_.Sat.Valuation.neg v (_root_.Sat.Literal.ofInt l)

/-- A clause with a non-falsified literal is satisfied by the valuation. -/
theorem satisfies_of_exists_not_neg (v : _root_.Sat.Valuation) :
    ∀ (ls : List _root_.Sat.Literal), (∃ l ∈ ls, ¬ v.neg l) → v.satisfies ls
  | [], h => by
      obtain ⟨_, hl, _⟩ := h
      simp at hl
  | l :: ls, ⟨m, hm, hnn⟩ => by
      intro hl
      rcases List.mem_cons.mp hm with rfl | hm'
      · exact absurd hl hnn
      · exact satisfies_of_exists_not_neg v ls ⟨m, hm', hnn⟩

/-- A refutation of a formula `T` that equals the DIMACS rows shows that no valuation satisfies
every row. This is the transfer used by all chunked certificates. -/
theorem not_dimacs_rows_of_proof (rows : List (List Int)) (T : _root_.Sat.Fmla)
    (hT : T = dimacsFmla rows) (hproof : _root_.Sat.Fmla.proof T _root_.Sat.Clause.nil)
    (v : _root_.Sat.Valuation) : ¬ ∀ row ∈ rows, DimacsRowSat v row := by
  intro hrows
  have hsat : v.satisfies_fmla T := by
    refine ⟨fun c hc => ?_⟩
    rw [hT] at hc
    unfold dimacsFmla at hc
    obtain ⟨row, hrow, rfl⟩ := List.mem_map.mp hc
    obtain ⟨l, hl, hnot⟩ := hrows row hrow
    exact satisfies_of_exists_not_neg v _ ⟨_, List.mem_map.mpr ⟨l, hl, rfl⟩, hnot⟩
  exact hproof v hsat

/-- One parsed record of a chunk file. -/
inductive ChunkLine where
  /-- An addition of an earlier chunk, with its literals. -/
  | external (id : Nat) (lits : Array Int)
  /-- An LRAT addition: id, literals, and hints. -/
  | add (id : Nat) (lits hints : Array Int)

/-- Read integers up to and including the terminating `0`; return the rest of the tokens. -/
meta def takeZeroTerminated (toks : List String) : Except String (Array Int × List String) :=
  go #[] toks
where
  go (acc : Array Int) : List String → Except String (Array Int × List String)
    | [] => .error "missing terminating 0"
    | t :: ts =>
        match t.toInt? with
        | some 0 => .ok (acc, ts)
        | some k => go (acc.push k) ts
        | none => .error s!"not an integer: {t}"

/-- Parse one non-comment chunk record. -/
meta def parseChunkLine (line : String) : Except String ChunkLine := do
  let toks := (line.splitOn " ").filter (· ≠ "")
  match toks with
  | "e" :: i :: rest =>
      match i.toNat?, takeZeroTerminated rest with
      | some n, .ok (lits, []) => pure (.external n lits)
      | _, _ => throw s!"bad external record: {line}"
  | "a" :: i :: rest =>
      match i.toNat?, takeZeroTerminated rest with
      | some n, .ok (lits, rest') =>
          match takeZeroTerminated rest' with
          | .ok (hints, []) => pure (.add n lits hints)
          | _ => throw s!"bad addition hints: {line}"
      | _, _ => throw s!"bad addition record: {line}"
  | _ => throw s!"unrecognised chunk record: {line}"

/-- Parse a whole chunk file. Blank lines and comment lines starting with `c` are skipped. -/
meta def parseChunk (text : String) : Except String (Array ChunkLine) := do
  let mut out := #[]
  for line in text.splitOn "\n" do
    let t := line.trimAscii.toString
    if t.isEmpty || t.startsWith "c" then continue
    out := out.push (← parseChunkLine t)
  pure out

/-- Parse DIMACS text: comment lines start with `c`, the header `p cnf n m` declares `m` clauses,
and each clause is a list of nonzero integers terminated by `0` (clauses may span lines). Returns
the clauses in file order. -/
meta def parseDimacs (text : String) : Except String (Array (Array Int)) := do
  let mut declared : Option Nat := none
  let mut clauses : Array (Array Int) := #[]
  let mut cur : Array Int := #[]
  for line in text.splitOn "\n" do
    let t := line.trimAscii.toString
    if t.isEmpty || t.startsWith "c" then continue
    if t.startsWith "p" then
      match (t.splitOn " ").filter (· ≠ "") with
      | ["p", "cnf", _, m] =>
          match m.toNat? with
          | some k => declared := some k
          | none => throw s!"bad DIMACS header: {t}"
      | _ => throw s!"bad DIMACS header: {t}"
      continue
    for tok in (t.splitOn " ").filter (· ≠ "") do
      match tok.toInt? with
      | some 0 =>
          clauses := clauses.push cur
          cur := #[]
      | some k => cur := cur.push k
      | none => throw s!"not an integer: {tok}"
  unless cur.isEmpty do throw "last DIMACS clause is not terminated by 0"
  match declared with
  | none => throw "missing DIMACS header"
  | some k =>
      unless clauses.size == k do
        throw s!"header declares {k} clauses, found {clauses.size}"
  pure clauses

/-- Name of the constant for addition `id` under the namespace `root`. -/
meta def lemmaName (root : Name) (id : Nat) : Name :=
  root.str s!"lem_{id}"

/-- Name of the refutation constant under `root`. -/
meta def refuteName (root : Name) : Name :=
  root.str "refute"

/-- Lazily build the proofs `ctx.proof (clause i)` for the input rows whose one-based ids are in
`wanted`. The descent follows the balanced `Fmla.and` tree that `buildConj` produces, so the work
is proportional to the requested clauses times the tree depth. `f` is the tree value. -/
meta partial def inputEntries (ctx : Expr) (arr : Array (Array Int)) (start stop : Nat) (f p : Expr)
    (wanted : List Nat) (acc : Std.HashMap Nat Mathlib.Tactic.Sat.Clause) :
    Std.HashMap Nat Mathlib.Tactic.Sat.Clause :=
  let inRange := wanted.filter fun i => start < i && i ≤ stop
  if inRange.isEmpty then acc else
  match stop - start with
  | 0 => acc
  | 1 =>
      let c := f.appArg!
      let proof := mkApp3 (Lean.mkConst ``_root_.Sat.Fmla.proof_of_subsumes) ctx c p
      acc.insert (start + 1) { lits := arr[start]!, expr := c, proof }
  | len =>
      let mid := start + len / 2
      let f₁ := f.appFn!.appArg!
      let f₂ := f.appArg!
      let p₁ := mkApp4 (Lean.mkConst ``_root_.Sat.Fmla.subsumes_left) ctx f₁ f₂ p
      let p₂ := mkApp4 (Lean.mkConst ``_root_.Sat.Fmla.subsumes_right) ctx f₁ f₂ p
      let acc := inputEntries ctx arr start mid f₁ p₁ inRange acc
      inputEntries ctx arr mid stop f₂ p₂ inRange acc

/-- A cons list is subsumed by its head clause alone. -/
theorem subsumes_cons_head (f : _root_.Sat.Fmla) (c : _root_.Sat.Clause) (rest : _root_.Sat.Fmla)
    (H : f.subsumes (c :: rest)) : f.subsumes [c] :=
  ⟨fun x hx => H.1 x (by
    rw [List.mem_singleton] at hx
    subst hx
    simp)⟩

/-- A cons list subsumes its tail. -/
theorem subsumes_cons_tail (f : _root_.Sat.Fmla) (c : _root_.Sat.Clause) (rest : _root_.Sat.Fmla)
    (H : f.subsumes (c :: rest)) : f.subsumes rest :=
  ⟨fun x hx => H.1 x (List.mem_cons_of_mem c hx)⟩

/-- A valuation satisfies a conjunction of formulas when it satisfies both. -/
theorem satisfies_fmla_and_iff (v : _root_.Sat.Valuation) (f g : _root_.Sat.Fmla) :
    v.satisfies_fmla (_root_.Sat.Fmla.and f g) ↔ v.satisfies_fmla f ∧ v.satisfies_fmla g := by
  constructor
  · rintro ⟨h⟩
    exact ⟨⟨fun c hc => h c (List.mem_append_left _ hc)⟩,
      ⟨fun c hc => h c (List.mem_append_right _ hc)⟩⟩
  · rintro ⟨⟨h₁⟩, ⟨h₂⟩⟩
    exact ⟨fun c hc => (List.mem_append.1 hc).elim (h₁ c) (h₂ c)⟩

/-- The empty formula is satisfied. -/
theorem satisfies_fmla_nil (v : _root_.Sat.Valuation) : v.satisfies_fmla [] :=
  ⟨fun _ hc => absurd hc (List.not_mem_nil)⟩

/-- A formula whose head clause and tail are satisfied is satisfied. -/
theorem satisfies_fmla_cons (v : _root_.Sat.Valuation) (c : _root_.Sat.Clause)
    (rest : _root_.Sat.Fmla) (hc : v.satisfies c) (hr : v.satisfies_fmla rest) :
    v.satisfies_fmla (c :: rest) :=
  ⟨fun x hx => (List.mem_cons.1 hx).elim (fun h => h ▸ hc) (hr.prop x)⟩

/-- If a formula `T` together with a hypothesis formula `hyp` refutes the empty clause, and every
valuation satisfying `T` satisfies `hyp`, then `T` refutes the empty clause. This is the composition
step of independent chunks. -/
theorem proof_nil_of_hyp (T hyp : _root_.Sat.Fmla)
    (hsat : ∀ v : _root_.Sat.Valuation, v.satisfies_fmla T → v.satisfies_fmla hyp)
    (h : (_root_.Sat.Fmla.and T hyp).proof _root_.Sat.Clause.nil) :
    T.proof _root_.Sat.Clause.nil :=
  fun v hT => h v ((satisfies_fmla_and_iff v T hyp).2 ⟨hT, hsat v hT⟩)

/-- Name of the span constant of the formula `n`. -/
meta def spanName (n : Name) : Name :=
  n.str "span"

/-- The clause positions of a family: its clauses are the rows `offset ..< offset + count` of the
DIMACS file. -/
structure FamilySpan where
  /-- Zero-based position of the first clause in the DIMACS file. -/
  offset : Nat
  /-- Number of clauses. -/
  count : Nat

/-- Read the span of the formula `n` from its constant `n.span`. -/
meta def readSpan (env : Environment) (n : Name) : Except String FamilySpan := do
  let some info := env.find? (spanName n)
    | throw s!"{n} has no span: declare it with lrat_formula_range or lrat_formula_dimacs"
  let some v := info.value?
    | throw s!"{spanName n} has no value"
  let args := v.getAppArgs
  match args[0]?.bind (·.rawNatLit?), args[1]?.bind (·.rawNatLit?) with
  | some o, some c => pure { offset := o, count := c }
  | _, _ => throw s!"malformed span of {n}"

/-- Input proofs of the clauses in `wanted` that lie in the formula `f`, where `p` is a proof of
`ctx.subsumes f`. A named formula with a span is a DIMACS range and is descended into by
`inputEntries`; a named formula without a span is unfolded; an `Fmla.and` node splits the proof with
`subsumes_left` and `subsumes_right`. The formula is a chain of families, so a chunk costs time in
proportion to the cited clauses and the number of families. -/
meta partial def chainEntries (env : Environment) (ctx : Expr) (arr : Array (Array Int)) (f p : Expr)
    (wanted : List Nat) (acc : Std.HashMap Nat Mathlib.Tactic.Sat.Clause) :
    Except String (Std.HashMap Nat Mathlib.Tactic.Sat.Clause) := do
  if let some n := f.constName? then
    let some info := env.find? n
      | throw s!"unknown formula {n}"
    let some v := info.value?
      | throw s!"formula {n} has no value"
    if (env.find? (spanName n)).isSome then
      let sp ← readSpan env n
      pure (inputEntries ctx arr sp.offset (sp.offset + sp.count) v p wanted acc)
    else
      chainEntries env ctx arr v p wanted acc
  else
    match f.getAppFnArgs with
    | (``_root_.Sat.Fmla.and, #[a, b]) =>
        let acc ← chainEntries env ctx arr a
          (mkApp4 (Lean.mkConst ``_root_.Sat.Fmla.subsumes_left) ctx a b p) wanted acc
        chainEntries env ctx arr b
          (mkApp4 (Lean.mkConst ``_root_.Sat.Fmla.subsumes_right) ctx a b p) wanted acc
    | _ => throw "unsupported formula shape: expected a family or an Fmla.and node"

/-- Input proofs of the hypothesis clauses of an independent chunk. `cur` is the cons chain of the
hypothesis clauses from position `k` on, `p` is a proof of `ctx.subsumes cur`; `ids.[k]` is the LRAT
id of the clause at position `k`, and only the ids in `wanted` are entered. -/
meta partial def listEntries (ctx : Expr) (lits : Array (Array Int)) (ids : Array Nat) (cur p : Expr)
    (k : Nat) (wanted : Std.HashSet Nat) (acc : Std.HashMap Nat Mathlib.Tactic.Sat.Clause) :
    Std.HashMap Nat Mathlib.Tactic.Sat.Clause :=
  match cur.getAppFnArgs with
  | (``List.cons, #[_, c, rest]) =>
      let acc := if wanted.contains ids[k]! then
          let h := mkApp4 (Lean.mkConst ``subsumes_cons_head) ctx c rest p
          acc.insert ids[k]!
            { lits := lits[k]!, expr := c, proof := mkApp3 (Lean.mkConst ``_root_.Sat.Fmla.proof_of_subsumes) ctx c h }
        else acc
      listEntries ctx lits ids rest (mkApp4 (Lean.mkConst ``subsumes_cons_tail) ctx c rest p)
        (k + 1) wanted acc
  | _ => acc

/-- Read a file relative to the directory of the file being elaborated, as for `include_str`.
Gzipped files (name ending in `.gz`) are decompressed. -/
meta def readRelativeText (path : String) : CoreM String := do
  let ctx ← readThe Core.Context
  let src := System.FilePath.mk ctx.fileName
  let some dir := src.parent
    | throwError "cannot compute parent directory of `{src}`"
  let file := dir / path
  if path.endsWith ".gz" then
    let out ← IO.Process.output { cmd := "gzip", args := #["-dc", file.toString] }
    if out.exitCode != 0 then
      throwError "gzip failed for {file}: {out.stderr}"
    return out.stdout
  else
    IO.FS.readFile file

/-- The type `List (List Int)` as an expression. -/
meta def listListIntType : Expr :=
  mkApp (Lean.mkConst ``List [Level.zero]) (mkApp (Lean.mkConst ``List [Level.zero]) (Lean.mkConst ``Int))

/-- Declare the family `name` of the clauses at zero-based positions `off ..< off + count` of the
DIMACS rows `arr`: the balanced tree `Fmla.and` of those clauses, and the span `name.span`. -/
meta def declareRange (name : Name) (arr : Array (Array Int)) (off count : Nat) : CoreM Unit := do
  if count = 0 then throwError "{name}: empty range"
  if off + count > arr.size then
    throwError "{name}: range {off} + {count} exceeds the {arr.size} clauses of the file"
  addDecl (Declaration.defnDecl {
    name := name
    levelParams := []
    type := Lean.mkConst ``_root_.Sat.Fmla
    value := Mathlib.Tactic.Sat.buildConj arr off (off + count)
    hints := ReducibilityHints.regular 0
    safety := DefinitionSafety.safe
  }) (forceExpose := true)
  addDecl (Declaration.defnDecl {
    name := spanName name
    levelParams := []
    type := Lean.mkConst ``FamilySpan
    value := mkApp2 (Lean.mkConst ``FamilySpan.mk) (mkRawNatLit off) (mkRawNatLit count)
    hints := ReducibilityHints.regular 0
    safety := DefinitionSafety.safe
  }) (forceExpose := true)

/-- Declare `tree` as the balanced formula tree of the whole DIMACS file `path`, with its span. The
file is parsed at elaboration time; the kernel never sees the text. -/
elab "lrat_formula_dimacs " tree:ident ppSpace path:str : command => Command.liftTermElabM do
  let text ← readRelativeText path.getString
  let arr ← match parseDimacs text with
    | .ok a => pure a
    | .error e => throwError "lrat_formula_dimacs {path.getString}: {e}"
  if arr.isEmpty then throwError "lrat_formula_dimacs {path.getString}: no clauses"
  declareRange tree.getId arr 0 arr.size

/-- Declare the family `name` as the clauses at positions `off ..< off + count` of the DIMACS file
`path`, with its span. Identify it with its rows by `lrat_formula_eq`. -/
elab "lrat_formula_range " name:ident ppSpace path:str ppSpace off:num ppSpace count:num :
    command => Command.liftTermElabM do
  let text ← readRelativeText path.getString
  let arr ← match parseDimacs text with
    | .ok a => pure a
    | .error e => throwError "lrat_formula_range {path.getString}: {e}"
  declareRange name.getId arr off.getNat count.getNat

/-- Declare `tree.eq : tree = dimacsFmla rows`, where `rows` is a Lean term of type
`List (List Int)`. The kernel checks the equation by `Eq.refl`. -/
elab "lrat_formula_eq " tree:ident ppSpace rows:term:max : command => Command.liftTermElabM do
  unless (← getEnv).contains tree.getId do
    throwError "lrat_formula_eq: {tree.getId} is not declared"
  let rowsE ← Term.elabTermEnsuringType rows listListIntType
  Term.synthesizeSyntheticMVarsNoPostponing
  let rowsE ← instantiateMVars rowsE
  let fmla := Lean.mkConst ``_root_.Sat.Fmla
  let treeC := Lean.mkConst tree.getId
  addDecl (Declaration.thmDecl {
    name := tree.getId ++ `eq
    levelParams := []
    type := mkApp3 (Lean.mkConst ``Eq [Level.one]) fmla treeC
      (mkApp (Lean.mkConst ``dimacsFmla) rowsE)
    value := mkApp2 (Lean.mkConst ``Eq.refl [Level.one]) fmla treeC
  })

/-- `dimacsFmla` distributes over concatenation of row lists. -/
theorem dimacsFmla_append (xs ys : List (List Int)) :
    dimacsFmla (xs ++ ys) = dimacsFmla xs ++ dimacsFmla ys := by
  unfold dimacsFmla
  exact List.map_append

/-- The conjunction of two formulas identified with row lists is identified with the concatenated
rows. This is the only lemma the join uses, so the join never evaluates a row list. -/
theorem fmla_and_eq {a b : _root_.Sat.Fmla} {xs ys : List (List Int)}
    (ha : a = dimacsFmla xs) (hb : b = dimacsFmla ys) :
    _root_.Sat.Fmla.and a b = dimacsFmla (xs ++ ys) := by
  subst ha hb
  exact (dimacsFmla_append xs ys).symm

/-- Declare `tree` as the conjunction of the families `fams` (the declared constants `F` with spans
and `F.eq`), in this order, over the DIMACS file `path`. The spans must be consecutive from `0` and
cover the whole file. `tree` is the right-nested `Fmla.and` chain of the families, and
`tree.eq : tree = dimacsFmla (R₁ ++ (R₂ ++ … ++ Rₖ))` is built from the families' equations by
`fmla_and_eq`; no row list is evaluated. -/
elab "lrat_formula_join " tree:ident ppSpace path:str fams:ident+ : command =>
    Command.liftTermElabM do
  let text ← readRelativeText path.getString
  let arr ← match parseDimacs text with
    | .ok a => pure a
    | .error e => throwError "lrat_formula_join {path.getString}: {e}"
  let names := fams.toList.map (·.getId)
  if names.isEmpty then throwError "lrat_formula_join {tree.getId}: no families"
  let env ← getEnv
  let mut next := 0
  let mut rowsOf : Array Expr := #[]
  for nm in names do
    let sp ← match readSpan env nm with
      | .ok s => pure s
      | .error e => throwError "lrat_formula_join {tree.getId}: {e}"
    unless sp.offset == next do
      throwError "lrat_formula_join {tree.getId}: {nm} starts at {sp.offset}, expected {next}"
    next := sp.offset + sp.count
    let some eqInfo := env.find? (nm ++ `eq)
      | throwError "lrat_formula_join {tree.getId}: {nm}.eq is not declared (lrat_formula_eq)"
    let some (_, _, rhs) := eqInfo.type.eq?
      | throwError "lrat_formula_join {tree.getId}: {nm}.eq is not an equation"
    unless rhs.getAppFn.isConstOf ``dimacsFmla && rhs.getAppNumArgs == 1 do
      throwError "lrat_formula_join {tree.getId}: {nm}.eq is not of the form F = dimacsFmla rows"
    rowsOf := rowsOf.push rhs.appArg!
  unless next == arr.size do
    throwError "lrat_formula_join {tree.getId}: families cover {next} of {arr.size} clauses"
  let k := names.length
  let mut node : Expr := Lean.mkConst names.getLast!
  let mut proof : Expr := Lean.mkConst (names.getLast! ++ `eq)
  for i in (List.range (k - 1)).reverse do
    let a := Lean.mkConst names[i]!
    let pa := Lean.mkConst (names[i]! ++ `eq)
    let rest := node
    proof := mkAppN (Lean.mkConst ``fmla_and_eq) #[a, rest, rowsOf[i]!, (← inferType proof).eq?.get!.2.2.appArg!, pa, proof]
    node := mkApp2 (Lean.mkConst ``_root_.Sat.Fmla.and) a rest
  let some (_, _, rhs) := (← inferType proof).eq?
    | throwError "lrat_formula_join {tree.getId}: internal error"
  addDecl (Declaration.defnDecl {
    name := tree.getId
    levelParams := []
    type := Lean.mkConst ``_root_.Sat.Fmla
    value := node
    hints := ReducibilityHints.regular 0
    safety := DefinitionSafety.safe
  }) (forceExpose := true)
  addDecl (Declaration.thmDecl {
    name := tree.getId ++ `eq
    levelParams := []
    type := mkApp3 (Lean.mkConst ``Eq [Level.one]) (Lean.mkConst ``_root_.Sat.Fmla)
      (Lean.mkConst tree.getId) rhs
    value := proof
  })

/-- Elaborate one independent chunk file against the formula `tree` of the DIMACS file `cnf`. The
chunk imports neither other chunks nor their proofs: each `e i lits 0` record is a clause cited from
an earlier chunk, given by its literals. The chunk declares
* `root.hyp : Sat.Fmla`, the cited clauses in record order;
* `root.lem_i : Fmla.proof (Fmla.and tree root.hyp) clause_i` for each addition `i`;
* `root.refute : Fmla.proof (Fmla.and tree root.hyp) []` when the chunk derives the empty clause.
A composition module with `satisfies_fmla_cons` and `proof_nil_of_hyp` chains the chunks. -/
elab "lrat_chunk_module " root:ident ppSpace tree:ident ppSpace cnf:str ppSpace path:str :
    command => Command.liftTermElabM do
  let text ← readRelativeText cnf.getString
  let arr ← match parseDimacs text with
    | .ok a => pure a
    | .error e => throwError "lrat_chunk_module {cnf.getString}: {e}"
  let n := arr.size
  let rootName := root.getId
  let chunkText ← readRelativeText path.getString
  let lines ← match parseChunk chunkText with
    | .ok ls => pure ls
    | .error e => throwError "lrat_chunk_module {path.getString}: {e}"
  let inputIds : List Nat := lines.toList.flatMap fun l => match l with
    | .add _ _ hints => hints.toList.filterMap fun h =>
        if 0 < h && h.toNat ≤ n then some h.toNat else none
    | _ => []
  let mut hypIds : Array Nat := #[]
  let mut hypLits : Array (Array Int) := #[]
  for l in lines do
    match l with
    | .external i lits =>
        hypIds := hypIds.push i
        hypLits := hypLits.push lits
    | _ => pure ()
  let hypSet : Std.HashSet Nat := hypIds.foldl (fun s i => s.insert i) {}
  unless hypSet.size == hypIds.size do
    throwError "lrat_chunk_module {path.getString}: duplicate hypothesis ids"
  let hypWanted : List Nat := lines.toList.flatMap fun l => match l with
    | .add _ _ hints => hints.toList.filterMap fun h =>
        if 0 < h && hypSet.contains h.toNat then some h.toNat else none
    | _ => []
  let clauseTy := Lean.mkConst ``_root_.Sat.Clause
  let hypE : Expr := Array.foldr
    (fun (lits : Array Int) (e : Expr) => mkApp3 (Lean.mkConst ``List.cons [Level.zero]) clauseTy
      (Mathlib.Tactic.Sat.buildClause lits) e)
    (mkApp (Lean.mkConst ``List.nil [Level.zero]) clauseTy) hypLits
  let hypName := rootName.str "hyp"
  addDecl (Declaration.defnDecl {
    name := hypName
    levelParams := []
    type := Lean.mkConst ``_root_.Sat.Fmla
    value := hypE
    hints := ReducibilityHints.regular 0
    safety := DefinitionSafety.safe
  }) (forceExpose := true)
  let treeC := Lean.mkConst tree.getId
  let hypC := Lean.mkConst hypName
  let ctx := mkApp2 (Lean.mkConst ``_root_.Sat.Fmla.and) treeC hypC
  let selfP := mkApp (Lean.mkConst ``_root_.Sat.Fmla.subsumes_self) ctx
  let inputP := mkApp4 (Lean.mkConst ``_root_.Sat.Fmla.subsumes_left) ctx treeC hypC selfP
  let db0 : Std.HashMap Nat Mathlib.Tactic.Sat.Clause ← match
      chainEntries (← getEnv) ctx arr treeC inputP inputIds {} with
    | .ok db => pure db
    | .error e => throwError "lrat_chunk_module {tree.getId}: {e}"
  let hypP := mkApp4 (Lean.mkConst ``_root_.Sat.Fmla.subsumes_right) ctx treeC hypC selfP
  let mut db := listEntries ctx hypLits hypIds hypE hypP 0
    (hypWanted.foldl (fun s i => s.insert i) {}) db0
  for l in lines do
    match l with
    | .add i ns hints =>
        let e := Mathlib.Tactic.Sat.buildClause ns
        match Mathlib.Tactic.Sat.buildProofStep db ns hints ctx e with
        | .error msg => throwError "lrat_chunk_module: addition {i}: {msg}"
        | .ok proof =>
            if ns.isEmpty then
              addDecl (Declaration.thmDecl {
                name := refuteName rootName
                levelParams := []
                type := mkApp2 (Lean.mkConst ``_root_.Sat.Fmla.proof) ctx e
                value := proof
              })
              return
            let name := lemmaName rootName i
            addDecl (Declaration.thmDecl {
              name := name
              levelParams := []
              type := mkApp2 (Lean.mkConst ``_root_.Sat.Fmla.proof) ctx e
              value := proof
            })
            db := db.insert i { lits := ns, expr := e, proof := Lean.mkConst name }
    | _ => pure ()

end Cubic.Sat.ChunkedLrat
