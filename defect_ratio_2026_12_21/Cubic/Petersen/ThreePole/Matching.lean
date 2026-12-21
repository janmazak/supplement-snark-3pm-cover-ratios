module
public import Cubic.Petersen.ThreePole.Basic
public import Mathlib.Data.List.Sublists
public import Aesop
public import Mathlib.Tactic.Set
public import Mathlib.Tactic.Tauto

@[expose] public section

/-!
# Pole matchings of the Petersen three-pole

Raw-list pole matching states and their finite completeness reflection.
The raw representation is retained for source compatibility. The matching
semantics include the three semiedges; they are not ordinary perfect matchings
of the internal graph. -/

namespace Cubic.Petersen.ThreePole

/-- A pole matching is a pair (T, E_int) of selected terminals and internal edges. -/
structure PoleMatching where
  terminals : List (Fin 9)
  edges : List (Sym2 (Fin 9))
deriving DecidableEq

/-- The first standard pole matching: terminal `0` with four internal edges. -/
def poleM1 : PoleMatching :=
  ⟨[0], [s(1, 2), s(3, 8), s(4, 6), s(5, 7)]⟩

/-- The second standard pole matching: terminal `0` with four internal edges. -/
def poleM2 : PoleMatching :=
  ⟨[0], [s(2, 3), s(1, 6), s(8, 5), s(7, 4)]⟩

/-- The third standard pole matching: terminal `3` with four internal edges. -/
def poleM3 : PoleMatching :=
  ⟨[3], [s(1, 2), s(0, 5), s(7, 4), s(6, 8)]⟩

/-- The fourth standard pole matching: terminal `3` with four internal edges. -/
def poleM4 : PoleMatching :=
  ⟨[3], [s(0, 1), s(2, 7), s(4, 6), s(8, 5)]⟩

/-- The fifth standard pole matching: terminal `4` with four internal edges. -/
def poleM5 : PoleMatching :=
  ⟨[4], [s(0, 5), s(1, 6), s(2, 7), s(3, 8)]⟩

/-- The sixth standard pole matching: terminal `4` with four internal edges. -/
def poleM6 : PoleMatching :=
  ⟨[4], [s(0, 1), s(2, 3), s(6, 8), s(5, 7)]⟩

/-- The seventh standard pole matching: all three terminals with three internal edges. -/
def poleM7 : PoleMatching :=
  ⟨[0, 3, 4], [s(1, 2), s(5, 7), s(6, 8)]⟩

/-- The eighth standard pole matching: all three terminals with three internal edges. -/
def poleM8 : PoleMatching :=
  ⟨[0, 3, 4], [s(2, 7), s(8, 5), s(1, 6)]⟩

/-- The eight standard pole matchings, in the order `poleM1` to `poleM8`. -/
def poleMatchingsList : List PoleMatching :=
  [poleM1, poleM2, poleM3, poleM4, poleM5, poleM6, poleM7, poleM8]

/-- A vertex v is incident to edge e. -/
def poleEdgeContains (e : Sym2 (Fin 9)) (v : Fin 9) : Bool :=
  v ∈ e

/-- Validity check: `M` uses valid terminals and edges, and gives degree one at every
    vertex of `Fin 9`. -/
def isPoleMatchingValid (M : PoleMatching) : Bool :=
  M.terminals.all (fun t => poleTerminals.contains t) &&
  M.edges.all (fun e => poleEdges.contains e) &&
  (List.finRange 9).all (fun v =>
    (M.edges.filter (fun e => poleEdgeContains e v)).length +
    (if M.terminals.contains v then 1 else 0) == 1)

/-- All 8 listed pole matchings are valid 1-factors on the Petersen 3-pole. -/
theorem pole_matchings_valid :
    poleMatchingsList.all isPoleMatchingValid = true := by
  decide

/-- Terminal depth distribution: six matchings have 1 terminal, two have 3 terminals. -/
theorem pole_matchings_terminal_counts :
    (poleMatchingsList.filter (fun M => M.terminals.length == 1)).length = 6 ∧
    (poleMatchingsList.filter (fun M => M.terminals.length == 3)).length = 2 := by
  decide

/-- Number of internal links uncovered by a triple of pole matchings. -/
def uncoveredLinks (M1 M2 M3 : PoleMatching) : ℕ :=
  (poleEdges.filter (fun e =>
    !M1.edges.contains e && !M2.edges.contains e && !M3.edges.contains e)).length

/-- Number of terminals uncovered by a triple of pole matchings. -/
def uncoveredTerminals (M1 M2 M3 : PoleMatching) : ℕ :=
  (poleTerminals.filter (fun t =>
    !M1.terminals.contains t && !M2.terminals.contains t && !M3.terminals.contains t)).length

/-- For every one of the 8^3 = 512 ordered triples,
    2 * uncoveredLinks + uncoveredTerminals >= 4 and uncoveredLinks >= 2. -/
theorem pole_all_512_triples_bound :
    poleMatchingsList.all (fun M1 =>
      poleMatchingsList.all (fun M2 =>
        poleMatchingsList.all (fun M3 =>
          (2 * uncoveredLinks M1 M2 M3 + uncoveredTerminals M1 M2 M3 >= 4) &&
          (uncoveredLinks M1 M2 M3 >= 2)))) = true := by
  decide

/-- Every triple with distinct terminals (terminal profile (1, 1, 1))
    leaves exactly 3 uncovered links (covering exactly 9 of the 12 internal links). -/
theorem pole_distinct_terminal_triples_cover_nine :
    poleMatchingsList.all (fun M1 =>
      poleMatchingsList.all (fun M2 =>
        poleMatchingsList.all (fun M3 =>
          (M1.terminals.length != 1 || M2.terminals.length != 1 || M3.terminals.length != 1 ||
           uncoveredTerminals M1 M2 M3 != 0) ||
          (uncoveredLinks M1 M2 M3 == 3)))) = true := by
  decide

/-- Explicit distinct-terminal triple (M1, M3, M5) attains 9 internal links. -/
theorem pole_triple_attains_nine :
    uncoveredLinks poleM1 poleM3 poleM5 = 3 ∧
    (12 - uncoveredLinks poleM1 poleM3 poleM5 = 9) := by
  decide

/-- Explicit triple (M8, M1, M3) with terminal depth profile (1, 2, 2)
    attains exactly 2 uncovered links. -/
theorem pole_triple_attains_two_uncovered :
    uncoveredLinks poleM8 poleM1 poleM3 = 2 := by
  decide

/-- Set equivalence of two pole matchings (same terminals and edges regardless of list order). -/
def poleMatchingSetEq (M1 M2 : PoleMatching) : Bool :=
  M1.terminals.all (fun t => M2.terminals.contains t) &&
  M2.terminals.all (fun t => M1.terminals.contains t) &&
  M1.edges.all (fun e => M2.edges.contains e) &&
  M2.edges.all (fun e => M1.edges.contains e)

/-- Sublists of fixed length k from a list. -/
def sublistsLen {α : Type} : ℕ → List α → List (List α)
  | 0, _ => [[]]
  | _ + 1, [] => []
  | k + 1, x :: xs => (sublistsLen k xs).map (x :: ·) ++ sublistsLen (k + 1) xs

/-- Candidate matchings with 1 terminal and 4 edges (3 * 495 = 1485). -/
def candidates1T4E : List PoleMatching :=
  (sublistsLen 1 poleTerminals).flatMap (fun ts =>
    (sublistsLen 4 poleEdges).map (fun es => ⟨ts, es⟩))

/-- Candidate matchings with 3 terminals and 3 edges (1 * 220 = 220). -/
def candidates3T3E : List PoleMatching :=
  (sublistsLen 3 poleTerminals).flatMap (fun ts =>
    (sublistsLen 3 poleEdges).map (fun es => ⟨ts, es⟩))

/-- Canonical candidates with duplicate-free, universe-ordered terminal and edge lists.
    The normalization and proof that these are the only two valid size patterns
    are given below. -/
def canonicalPoleCandidates : List PoleMatching :=
  candidates1T4E ++ candidates3T3E

/-- Canonical set representation of a raw pole matching.  The two lists are
    rebuilt in the fixed universe order, so terminal repetitions and arbitrary
    input order disappear. -/
def canonicalizePoleMatching (M : PoleMatching) : PoleMatching :=
  ⟨poleTerminals.filter (fun t => M.terminals.contains t),
   poleEdges.filter (fun e => M.edges.contains e)⟩

/-- A terminal lies in the canonical form exactly when it is a pole terminal in the raw
    matching. -/
lemma mem_canonicalizePoleMatching_terminals (M : PoleMatching) (t : Fin 9) :
    t ∈ (canonicalizePoleMatching M).terminals ↔
      t ∈ poleTerminals ∧ t ∈ M.terminals := by
  simp [canonicalizePoleMatching]

/-- An edge lies in the canonical form exactly when it is a pole edge in the raw matching. -/
lemma mem_canonicalizePoleMatching_edges (M : PoleMatching) (e : Sym2 (Fin 9)) :
    e ∈ (canonicalizePoleMatching M).edges ↔
      e ∈ poleEdges ∧ e ∈ M.edges := by
  simp [canonicalizePoleMatching]

/-- The Boolean validity test holds exactly when terminals and edges are pole data and every
    vertex has incidence one. -/
lemma isPoleMatchingValid_eq_true_iff (M : PoleMatching) :
    isPoleMatchingValid M = true ↔
      (∀ t ∈ M.terminals, t ∈ poleTerminals) ∧
      (∀ e ∈ M.edges, e ∈ poleEdges) ∧
      (∀ v ∈ List.finRange 9,
        (M.edges.filter (fun e => poleEdgeContains e v)).length +
          (if v ∈ M.terminals then 1 else 0) = 1) := by
  simp [isPoleMatchingValid]
  tauto

/-- The edge list of a value accepted by the original checker cannot contain
    repetitions.  This is the key fact that lets us pass from the raw list
    representation to a genuine finite set of internal edges. -/
lemma valid_pole_matching_edges_nodup (M : PoleMatching)
    (hM : isPoleMatchingValid M = true) : M.edges.Nodup := by
  rw [List.nodup_iff_count_le_one]
  intro e
  by_cases he : e ∈ M.edges
  · induction e using Sym2.ind with
    | _ x y =>
      have hContains : poleEdgeContains s(x, y) x = true := by
        simp [poleEdgeContains]
      have hDegree := (isPoleMatchingValid_eq_true_iff M).mp hM |>.2.2 x (by simp)
      have hFilterLength :
          (M.edges.filter (fun f => poleEdgeContains f x)).length ≤ 1 := by
        omega
      have hCount :
          (M.edges.filter (fun f => poleEdgeContains f x)).count s(x, y) =
            M.edges.count s(x, y) := by
        induction M.edges with
        | nil => simp
        | cons a es ih =>
          by_cases ha : poleEdgeContains a x
          · rw [List.filter_cons]
            simp only [ha, ite_true]
            rw [List.count_cons, ih, List.count_cons]
          · have hne : a ≠ s(x, y) := by
              intro hae
              subst a
              exact ha hContains
            simp [ha, hne, ih]
      rw [← hCount]
      exact List.count_le_length.trans hFilterLength
  · simp [List.count_eq_zero.mpr he]

/-- For a valid raw matching, the canonical edge list is a permutation of the raw edge list. -/
lemma valid_canonicalize_edges_perm_raw (M : PoleMatching)
    (hM : isPoleMatchingValid M = true) :
    (canonicalizePoleMatching M).edges.Perm M.edges := by
  have hParts := (isPoleMatchingValid_eq_true_iff M).mp hM
  have hRawNodup := valid_pole_matching_edges_nodup M hM
  have hPoleNodup : poleEdges.Nodup := by decide
  have hCanonicalNodup : (canonicalizePoleMatching M).edges.Nodup := by
    exact hPoleNodup.filter _
  apply (List.perm_ext_iff_of_nodup hCanonicalNodup hRawNodup).2
  intro e
  rw [mem_canonicalizePoleMatching_edges]
  constructor
  · exact And.right
  · intro he
    exact ⟨hParts.2.1 e he, he⟩

/-- A valid raw value is set-equivalent to its canonicalization.  In
    particular, repeated terminal entries are semantically irrelevant, while
    repeated edge entries have already been ruled out by validity. -/
lemma valid_pole_matching_setEq_canonicalize (M : PoleMatching)
    (hM : isPoleMatchingValid M = true) :
    poleMatchingSetEq M (canonicalizePoleMatching M) = true := by
  have hParts := (isPoleMatchingValid_eq_true_iff M).mp hM
  simp only [poleMatchingSetEq, Bool.and_eq_true, List.all_eq_true]
  refine ⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩
  · intro t ht
    have hc := (mem_canonicalizePoleMatching_terminals M t).2
      ⟨hParts.1 t ht, ht⟩
    simpa using hc
  · intro t ht
    have hc := (mem_canonicalizePoleMatching_terminals M t).1 ht |>.2
    simpa using hc
  · intro e he
    have hc := (mem_canonicalizePoleMatching_edges M e).2
      ⟨hParts.2.1 e he, he⟩
    simpa using hc
  · intro e he
    have hc := (mem_canonicalizePoleMatching_edges M e).1 he |>.2
    simpa using hc

/-- Canonicalization preserves the original Boolean validity checker on every
    accepted raw input. -/
lemma canonicalizePoleMatching_valid (M : PoleMatching)
    (hM : isPoleMatchingValid M = true) :
    isPoleMatchingValid (canonicalizePoleMatching M) = true := by
  have hParts := (isPoleMatchingValid_eq_true_iff M).mp hM
  apply (isPoleMatchingValid_eq_true_iff (canonicalizePoleMatching M)).2
  refine ⟨?_, ?_, ?_⟩
  · intro t ht
    exact (mem_canonicalizePoleMatching_terminals M t).1 ht |>.1
  · intro e he
    exact (mem_canonicalizePoleMatching_edges M e).1 he |>.1
  · have hEdgePerm := valid_canonicalize_edges_perm_raw M hM
    intro v hv
    have hLengths := (hEdgePerm.filter (fun e => poleEdgeContains e v)).length_eq
    have hTerminal :
        v ∈ (canonicalizePoleMatching M).terminals ↔ v ∈ M.terminals := by
      rw [mem_canonicalizePoleMatching_terminals]
      constructor
      · exact And.right
      · intro h
        exact ⟨hParts.1 v h, h⟩
    have hDegree := hParts.2.2 v (by simp)
    by_cases hvt : v ∈ M.terminals
    · simp only [hvt, ite_eq_left] at hDegree
      have hvc : v ∈ (canonicalizePoleMatching M).terminals := hTerminal.2 hvt
      simpa only [hvc, ite_eq_left, hLengths] using hDegree
    · have hvc : v ∉ (canonicalizePoleMatching M).terminals :=
        fun h => hvt (hTerminal.1 h)
      simpa only [hvt, hvc, ite_eq_right, hLengths] using hDegree

/-- Sum of the internal-edge incidences over the nine pole vertices. -/
def poleIncidenceSum (es : List (Sym2 (Fin 9))) : Nat :=
  (List.finRange 9).map
    (fun v => (es.filter (fun e => poleEdgeContains e v)).length) |>.sum

/-- Every internal edge of the fixed Petersen pole has two distinct ends. -/
lemma pole_edge_has_two_incident_vertices (e : Sym2 (Fin 9)) (he : e ∈ poleEdges) :
    ((List.finRange 9).filter (fun v => poleEdgeContains e v)).length = 2 := by
  have hAll : poleEdges.all (fun f =>
      ((List.finRange 9).filter (fun v => poleEdgeContains f v)).length == 2) = true := by
    decide
  have := List.all_eq_true.mp hAll e he
  simpa using this

/-- The pole incidence sum splits off the incidence count of the head edge. -/
lemma pole_incidence_sum_cons (e : Sym2 (Fin 9)) (es : List (Sym2 (Fin 9))) :
    poleIncidenceSum (e :: es) =
      ((List.finRange 9).filter (fun v => poleEdgeContains e v)).length +
        poleIncidenceSum es := by
  unfold poleIncidenceSum
  generalize List.finRange 9 = vs
  induction vs with
  | nil => simp
  | cons v vs ih =>
      by_cases hev : poleEdgeContains e v
      · simp [hev, ih]
        omega
      · simp [hev, ih]
        omega

/-- Handshake identity for a list of genuine pole edges, with occurrences
    counted separately. -/
lemma pole_incidence_sum_eq_twice_length (es : List (Sym2 (Fin 9)))
    (hes : ∀ e ∈ es, e ∈ poleEdges) :
    poleIncidenceSum es = 2 * es.length := by
  induction es with
  | nil => simp [poleIncidenceSum]
  | cons e es ih =>
      rw [pole_incidence_sum_cons, pole_edge_has_two_incident_vertices e (hes e (by simp))]
      rw [ih (fun f hf => hes f (by simp [hf]))]
      simp
      omega

/-- For canonical terminals, summing their incidence indicators over all nine
    vertices is exactly the canonical terminal-list length. -/
lemma canonical_terminal_indicator_sum (M : PoleMatching) :
    ((List.finRange 9).map
      (fun v => if v ∈ (canonicalizePoleMatching M).terminals then 1 else 0)).sum =
        (canonicalizePoleMatching M).terminals.length := by
  by_cases h0 : (0 : Fin 9) ∈ M.terminals <;>
    by_cases h3 : (3 : Fin 9) ∈ M.terminals <;>
    by_cases h4 : (4 : Fin 9) ∈ M.terminals <;>
    simp [canonicalizePoleMatching, poleTerminals, h0, h3, h4]
  all_goals decide

/-- The nine degree-one equations give the basic pole handshake identity. -/
lemma valid_canonical_pole_size_equation (M : PoleMatching)
    (hM : isPoleMatchingValid M = true) :
    2 * (canonicalizePoleMatching M).edges.length +
      (canonicalizePoleMatching M).terminals.length = 9 := by
  let C := canonicalizePoleMatching M
  have hC := canonicalizePoleMatching_valid M hM
  have hParts := (isPoleMatchingValid_eq_true_iff C).mp hC
  have hIncidence := pole_incidence_sum_eq_twice_length C.edges hParts.2.1
  have hTerminal := canonical_terminal_indicator_sum M
  have hDegreeSum :
      poleIncidenceSum C.edges +
          ((List.finRange 9).map (fun v => if v ∈ C.terminals then 1 else 0)).sum = 9 := by
    unfold poleIncidenceSum
    have hPointwise :
        (List.finRange 9).map (fun v =>
            (C.edges.filter (fun e => poleEdgeContains e v)).length +
              (if v ∈ C.terminals then 1 else 0)) =
          (List.finRange 9).map (fun _ => 1) := by
      apply List.map_congr_left
      intro v hv
      exact hParts.2.2 v hv
    rw [← List.sum_map_add]
    rw [hPointwise]
    decide
  change 2 * C.edges.length + C.terminals.length = 9
  change ((List.finRange 9).map
      (fun v => if v ∈ C.terminals then 1 else 0)).sum = C.terminals.length at hTerminal
  omega

/-- The handshake identity forces the only two possible canonical size
    profiles: one terminal with four internal edges, or three terminals with
    three internal edges. -/
lemma valid_canonical_pole_size_patterns (M : PoleMatching)
    (hM : isPoleMatchingValid M = true) :
    ((canonicalizePoleMatching M).terminals.length = 1 ∧
      (canonicalizePoleMatching M).edges.length = 4) ∨
    ((canonicalizePoleMatching M).terminals.length = 3 ∧
      (canonicalizePoleMatching M).edges.length = 3) := by
  have hEquation := valid_canonical_pole_size_equation M hM
  have hTerminalLe : (canonicalizePoleMatching M).terminals.length ≤ 3 := by
    have hSub : List.Sublist (canonicalizePoleMatching M).terminals poleTerminals := by
      exact List.filter_sublist
    have := hSub.length_le
    simpa [poleTerminals] using this
  omega

/-- Raw-list version of the forced size profiles.  The terminal length is the
    number of distinct selected terminals; validity itself forces the raw edge
    list to be duplicate-free. -/
theorem valid_pole_matching_distinct_terminal_edge_counts (M : PoleMatching)
    (hM : isPoleMatchingValid M = true) :
    ((canonicalizePoleMatching M).terminals.length = 1 ∧ M.edges.length = 4) ∨
    ((canonicalizePoleMatching M).terminals.length = 3 ∧ M.edges.length = 3) := by
  have hLengths := (valid_canonicalize_edges_perm_raw M hM).length_eq
  rcases valid_canonical_pole_size_patterns M hM with h14 | h33
  · exact Or.inl ⟨h14.1, hLengths ▸ h14.2⟩
  · exact Or.inr ⟨h33.1, hLengths ▸ h33.2⟩

/-- The repository's custom `sublistsLen` enumerator has the same members as
    Mathlib's standard fixed-length sublist enumerator. -/
lemma sublistsLen_perm_list_sublistsLen {alpha : Type} (n : Nat) (xs : List alpha) :
    List.Perm (sublistsLen n xs) (List.sublistsLen n xs) := by
  induction xs generalizing n with
  | nil => cases n <;> simp [sublistsLen]
  | cons x xs ih =>
      cases n with
      | zero => simp [sublistsLen]
      | succ n =>
          rw [sublistsLen, List.sublistsLen_succ_cons]
          exact (((ih n).map (fun ys => x :: ys)).append (ih (n + 1))).trans
            List.perm_append_comm

/-- A list is in `sublistsLen n xs` exactly when it is a sublist of `xs` of length `n`. -/
lemma mem_sublistsLen_iff {alpha : Type} {n : Nat} {ys xs : List alpha} :
    ys ∈ sublistsLen n xs ↔ List.Sublist ys xs ∧ ys.length = n := by
  rw [(sublistsLen_perm_list_sublistsLen n xs).mem_iff]
  exact List.mem_sublistsLen

/-- Every accepted raw matching canonicalizes into the already scanned list of
    1T/4E and 3T/3E candidates. -/
lemma valid_canonicalize_mem_candidates (M : PoleMatching)
    (hM : isPoleMatchingValid M = true) :
    canonicalizePoleMatching M ∈ canonicalPoleCandidates := by
  let C := canonicalizePoleMatching M
  have hTerminalSub : List.Sublist C.terminals poleTerminals := by
    exact List.filter_sublist
  have hEdgeSub : List.Sublist C.edges poleEdges := by
    exact List.filter_sublist
  rcases valid_canonical_pole_size_patterns M hM with h14 | h33
  · apply List.mem_append_left candidates3T3E
    simp only [candidates1T4E, List.mem_flatMap, List.mem_map]
    refine ⟨C.terminals, (mem_sublistsLen_iff).2 ⟨hTerminalSub, h14.1⟩,
      C.edges, (mem_sublistsLen_iff).2 ⟨hEdgeSub, h14.2⟩, ?_⟩
    rfl
  · apply List.mem_append_right candidates1T4E
    simp only [candidates3T3E, List.mem_flatMap, List.mem_map]
    refine ⟨C.terminals, (mem_sublistsLen_iff).2 ⟨hTerminalSub, h33.1⟩,
      C.edges, (mem_sublistsLen_iff).2 ⟨hEdgeSub, h33.2⟩, ?_⟩
    rfl

/-- Every valid canonical candidate is set-equivalent to one of the eight listed
    matchings. This is a finite scan, not yet a theorem about arbitrary list
    representations of `PoleMatching`. -/
theorem canonical_pole_candidate_list_complete :
    (canonicalPoleCandidates.filter isPoleMatchingValid).all
      (fun M => poleMatchingsList.any (fun M' => poleMatchingSetEq M M')) = true := by
  decide

/-- Exactly eight canonical candidates pass the Boolean validity test. -/
theorem canonical_pole_candidate_count_exact :
    (canonicalPoleCandidates.filter isPoleMatchingValid).length = 8 := by
  decide

/-- Prop-level set equivalence reflected by `poleMatchingSetEq`. -/
def PoleMatchingSetEquivalent (M1 M2 : PoleMatching) : Prop :=
  (∀ t, t ∈ M1.terminals ↔ t ∈ M2.terminals) ∧
  (∀ e, e ∈ M1.edges ↔ e ∈ M2.edges)

/-- The Boolean set-equality test agrees with `PoleMatchingSetEquivalent`. -/
lemma poleMatchingSetEq_eq_true_iff (M1 M2 : PoleMatching) :
    poleMatchingSetEq M1 M2 = true ↔ PoleMatchingSetEquivalent M1 M2 := by
  simp [poleMatchingSetEq, PoleMatchingSetEquivalent]
  aesop

/-- Set equivalence of pole matchings is transitive. -/
lemma PoleMatchingSetEquivalent.trans {M1 M2 M3 : PoleMatching}
    (h12 : PoleMatchingSetEquivalent M1 M2)
    (h23 : PoleMatchingSetEquivalent M2 M3) :
    PoleMatchingSetEquivalent M1 M3 := by
  refine ⟨fun t => (h12.1 t).trans (h23.1 t),
    fun e => (h12.2 e).trans (h23.2 e)⟩

/-- Set equivalence of pole matchings is symmetric. -/
lemma PoleMatchingSetEquivalent.symm {M1 M2 : PoleMatching}
    (h : PoleMatchingSetEquivalent M1 M2) :
    PoleMatchingSetEquivalent M2 M1 := by
  exact ⟨fun t => (h.1 t).symm, fun e => (h.2 e).symm⟩

/-- The eight displayed representatives are pairwise distinct under set
    semantics. -/
theorem pole_listed_seteq_only_when_equal :
    poleMatchingsList.all (fun M1 =>
      poleMatchingsList.all (fun M2 =>
        (!poleMatchingSetEq M1 M2) || (M1 == M2))) = true := by
  decide

/-- Two listed pole matchings that are set-equivalent are equal. -/
lemma listed_pole_matching_eq_of_setEquivalent {M1 M2 : PoleMatching}
    (hM1 : M1 ∈ poleMatchingsList) (hM2 : M2 ∈ poleMatchingsList)
    (hEq : PoleMatchingSetEquivalent M1 M2) : M1 = M2 := by
  have h1 := List.all_eq_true.mp pole_listed_seteq_only_when_equal M1 hM1
  have h2 := List.all_eq_true.mp h1 M2 hM2
  have hBool := (poleMatchingSetEq_eq_true_iff M1 M2).2 hEq
  simpa [hBool] using h2

/-- Universal completeness of the eight-state list for the original raw-list
    representation.  This closes the reflection gap in the previous finite
    scan: every value accepted by `isPoleMatchingValid`, including values with
    repeated terminal entries or permuted edges, denotes one of the eight
    listed states. -/
theorem valid_pole_matching_universal_complete (M : PoleMatching)
    (hM : isPoleMatchingValid M = true) :
    ∃ M' ∈ poleMatchingsList, poleMatchingSetEq M M' = true := by
  let C := canonicalizePoleMatching M
  have hCandidate : C ∈ canonicalPoleCandidates :=
    valid_canonicalize_mem_candidates M hM
  have hCValid : isPoleMatchingValid C = true :=
    canonicalizePoleMatching_valid M hM
  have hFiltered : C ∈ canonicalPoleCandidates.filter isPoleMatchingValid := by
    simp [hCandidate, hCValid]
  have hAny := List.all_eq_true.mp canonical_pole_candidate_list_complete C hFiltered
  obtain ⟨M', hM'List, hCM'⟩ := List.any_eq_true.mp hAny
  refine ⟨M', hM'List, ?_⟩
  apply (poleMatchingSetEq_eq_true_iff M M').2
  exact ((poleMatchingSetEq_eq_true_iff M C).1
    (valid_pole_matching_setEq_canonicalize M hM)).trans
      ((poleMatchingSetEq_eq_true_iff C M').1 hCM')

/-- Exact eight-state classification, up to the set semantics appropriate for
    raw terminal lists.  This is the reflected form of
    `lemma:3pole_properties` (b)--(c). -/
theorem valid_pole_matching_exists_unique_listed_state (M : PoleMatching)
    (hM : isPoleMatchingValid M = true) :
    ∃! M', M' ∈ poleMatchingsList ∧ poleMatchingSetEq M M' = true := by
  obtain ⟨M', hList, hEq⟩ := valid_pole_matching_universal_complete M hM
  refine ⟨M', ⟨hList, hEq⟩, ?_⟩
  intro N hN
  apply listed_pole_matching_eq_of_setEquivalent hN.1 hList
  exact ((poleMatchingSetEq_eq_true_iff M N).1 hN.2).symm.trans
    ((poleMatchingSetEq_eq_true_iff M M').1 hEq)

/-- Set-equivalent pole matchings have the same terminal membership. -/
lemma PoleMatchingSetEquivalent.terminals_contains_eq {M1 M2 : PoleMatching}
    (h : PoleMatchingSetEquivalent M1 M2) (t : Fin 9) :
    M1.terminals.contains t = M2.terminals.contains t := by
  apply Bool.eq_iff_iff.mpr
  simpa using h.1 t

/-- Set-equivalent pole matchings have the same edge membership. -/
lemma PoleMatchingSetEquivalent.edges_contains_eq {M1 M2 : PoleMatching}
    (h : PoleMatchingSetEquivalent M1 M2) (e : Sym2 (Fin 9)) :
    M1.edges.contains e = M2.edges.contains e := by
  apply Bool.eq_iff_iff.mpr
  simpa using h.2 e

/-- `uncoveredLinks` is unchanged when each matching is replaced by a set-equivalent one. -/
lemma uncoveredLinks_congr_setEquivalent
    {M1 M2 M3 N1 N2 N3 : PoleMatching}
    (h1 : PoleMatchingSetEquivalent M1 N1)
    (h2 : PoleMatchingSetEquivalent M2 N2)
    (h3 : PoleMatchingSetEquivalent M3 N3) :
    uncoveredLinks M1 M2 M3 = uncoveredLinks N1 N2 N3 := by
  unfold uncoveredLinks
  have he1 : M1.edges.contains = N1.edges.contains :=
    funext h1.edges_contains_eq
  have he2 : M2.edges.contains = N2.edges.contains :=
    funext h2.edges_contains_eq
  have he3 : M3.edges.contains = N3.edges.contains :=
    funext h3.edges_contains_eq
  rw [he1, he2, he3]

/-- `uncoveredTerminals` is unchanged when each matching is replaced by a set-equivalent one. -/
lemma uncoveredTerminals_congr_setEquivalent
    {M1 M2 M3 N1 N2 N3 : PoleMatching}
    (h1 : PoleMatchingSetEquivalent M1 N1)
    (h2 : PoleMatchingSetEquivalent M2 N2)
    (h3 : PoleMatchingSetEquivalent M3 N3) :
    uncoveredTerminals M1 M2 M3 = uncoveredTerminals N1 N2 N3 := by
  unfold uncoveredTerminals
  have ht1 : M1.terminals.contains = N1.terminals.contains :=
    funext h1.terminals_contains_eq
  have ht2 : M2.terminals.contains = N2.terminals.contains :=
    funext h2.terminals_contains_eq
  have ht3 : M3.terminals.contains = N3.terminals.contains :=
    funext h3.terminals_contains_eq
  rw [ht1, ht2, ht3]

/-- Generic three-state lifting principle.  Any property invariant under the
    reflected set semantics and checked on all 512 listed triples holds for
    every triple accepted by the raw Boolean validity checker. -/
theorem valid_pole_triple_induction
    (P : PoleMatching → PoleMatching → PoleMatching → Prop)
    (hInvariant : ∀ M1 M2 M3 N1 N2 N3,
      PoleMatchingSetEquivalent M1 N1 →
      PoleMatchingSetEquivalent M2 N2 →
      PoleMatchingSetEquivalent M3 N3 →
      P N1 N2 N3 → P M1 M2 M3)
    (hListed : ∀ N1 ∈ poleMatchingsList, ∀ N2 ∈ poleMatchingsList,
      ∀ N3 ∈ poleMatchingsList, P N1 N2 N3)
    (M1 M2 M3 : PoleMatching)
    (hM1 : isPoleMatchingValid M1 = true)
    (hM2 : isPoleMatchingValid M2 = true)
    (hM3 : isPoleMatchingValid M3 = true) :
    P M1 M2 M3 := by
  obtain ⟨N1, hN1, hEq1⟩ := valid_pole_matching_universal_complete M1 hM1
  obtain ⟨N2, hN2, hEq2⟩ := valid_pole_matching_universal_complete M2 hM2
  obtain ⟨N3, hN3, hEq3⟩ := valid_pole_matching_universal_complete M3 hM3
  exact hInvariant M1 M2 M3 N1 N2 N3
    ((poleMatchingSetEq_eq_true_iff M1 N1).1 hEq1)
    ((poleMatchingSetEq_eq_true_iff M2 N2).1 hEq2)
    ((poleMatchingSetEq_eq_true_iff M3 N3).1 hEq3)
    (hListed N1 hN1 N2 hN2 N3 hN3)

/-- Universal form of the 512-triple lower bound.  Unlike the original table
    theorem, this quantifies over arbitrary raw `PoleMatching` values and uses
    the normalization/reflection theorem above.  This is
    `lemma:3pole_properties` (e). -/
theorem valid_pole_all_triples_bound (M1 M2 M3 : PoleMatching)
    (hM1 : isPoleMatchingValid M1 = true)
    (hM2 : isPoleMatchingValid M2 = true)
    (hM3 : isPoleMatchingValid M3 = true) :
    2 * uncoveredLinks M1 M2 M3 + uncoveredTerminals M1 M2 M3 ≥ 4 ∧
      uncoveredLinks M1 M2 M3 ≥ 2 := by
  apply valid_pole_triple_induction
    (fun A B C =>
      2 * uncoveredLinks A B C + uncoveredTerminals A B C ≥ 4 ∧
        uncoveredLinks A B C ≥ 2)
    _ _ M1 M2 M3 hM1 hM2 hM3
  · intro A B C X Y Z hAX hBY hCZ hXYZ
    rw [uncoveredLinks_congr_setEquivalent hAX hBY hCZ,
      uncoveredTerminals_congr_setEquivalent hAX hBY hCZ]
    exact hXYZ
  · intro X hX Y hY Z hZ
    have h1 := List.all_eq_true.mp pole_all_512_triples_bound X hX
    have h2 := List.all_eq_true.mp h1 Y hY
    have h3 := List.all_eq_true.mp h2 Z hZ
    simpa using h3

/-! ## Explicit semiedge semantics

The source checker counts an exposed terminal as one incidence at its attachment
vertex.  The following names expose that meaning without pretending that a
pole matching is an ordinary perfect matching of `graph`. -/

def IsValid (M : PoleMatching) : Prop := isPoleMatchingValid M = true

/-- The number of internal edges of `M` at the pole vertex `v`. -/
def internalIncidenceCount (M : PoleMatching) (v : Fin 9) : Nat :=
  (M.edges.filter (fun e => poleEdgeContains e v)).length

/-- The number of internal edges plus terminal semiedges of `M` at the pole vertex `v`. -/
def semiedgeIncidenceCount (M : PoleMatching) (v : Fin 9) : Nat :=
  internalIncidenceCount M v + (if v ∈ M.terminals then 1 else 0)

/-- A pole matching is valid exactly when its terminals and edges are pole data and every vertex
    has semiedge incidence one. -/
theorem isValid_iff (M : PoleMatching) :
    IsValid M ↔
      (∀ t ∈ M.terminals, t ∈ poleTerminals) ∧
      (∀ e ∈ M.edges, e ∈ poleEdges) ∧
      (∀ v ∈ List.finRange 9, semiedgeIncidenceCount M v = 1) := by
  unfold IsValid semiedgeIncidenceCount internalIncidenceCount
  exact isPoleMatchingValid_eq_true_iff M

/-- In a valid pole matching every vertex has semiedge incidence exactly one. -/
theorem valid_internal_incidence_plus_terminal (M : PoleMatching)
    (hM : IsValid M) (v : Fin 9) :
    semiedgeIncidenceCount M v = 1 := by
  exact (isValid_iff M).mp hM |>.2.2 v (by simp)

/- A complementary pole factor must complement both internal edges and
semiedges. Complementing only internal edges need not give degree two at
terminal vertices. Path-passage and cycle-decomposition theorems are outside
this extraction of the existing matching-state results. -/

end Cubic.Petersen.ThreePole
