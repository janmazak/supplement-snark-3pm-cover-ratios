module

public import SnarkBounds.CC5Dilution
public import SnarkBounds.CC5MixedPole

@[expose] public section


/-!
# Pole indices of dilution columns

Each local vertex of a dilution column is identified with a pole index
(`locIdx`, the value of the `Fin` vertex). The pole data `poleA`, `poleN` of
`CC5MixedPole` are checked against the local graphs and terminal maps by kernel
computations; this gives the dictionary used by the column-mask reflection.
-/

namespace SnarkBounds
namespace CC5DilutionColumnIndex

open SnarkBounds.CC5MixedPole

/-- The pole kind of a dilution column (`true` = active). -/
def kb : CC5DilutionKind → Bool
  | .active => true
  | .neutral => false

/-- Number of vertices of one side of a column of the given kind. -/
def kindN : CC5DilutionKind → Nat
  | .active => 25
  | .neutral => 7

/-- Pole index of a local vertex. -/
def locIdx : (k : CC5DilutionKind) → cc5DilutionLocalVertex k → Nat
  | .active, u => (u : Fin 25).val
  | .neutral, u => (u : Fin 7).val

theorem kb_pole_n (k : CC5DilutionKind) : (pole (kb k)).n = kindN k := by
  cases k <;> rfl

theorem locIdx_lt (k : CC5DilutionKind) (u : cc5DilutionLocalVertex k) :
    locIdx k u < kindN k := by
  cases k with
  | active => exact (u : Fin 25).isLt
  | neutral => exact (u : Fin 7).isLt

theorem locIdx_injective (k : CC5DilutionKind) : Function.Injective (locIdx k) := by
  cases k with
  | active => intro u v h; exact Fin.ext h
  | neutral => intro u v h; exact Fin.ext h

theorem exists_locIdx (k : CC5DilutionKind) (j : Nat) (hj : j < kindN k) :
    ∃ u : cc5DilutionLocalVertex k, locIdx k u = j := by
  cases k with
  | active => exact ⟨(⟨j, hj⟩ : Fin 25), rfl⟩
  | neutral => exact ⟨(⟨j, hj⟩ : Fin 7), rfl⟩

/-- Pole index of a terminal in a column of kind `k`. -/
def poleTermIdx : Bool → DTerminal → Nat
  | true, .u => poleA.tu
  | true, .v => poleA.tv
  | true, .w => poleA.tw
  | true, .x => poleA.tx
  | true, .y => poleA.ty
  | false, .u => poleN.tu
  | false, .v => poleN.tv
  | false, .w => poleN.tw
  | false, .x => poleN.tx
  | false, .y => poleN.ty

theorem locIdx_terminal (k : CC5DilutionKind) (s : DTerminal) :
    locIdx k (cc5DilutionTerminal k s) = poleTermIdx (kb k) s := by
  cases k <;> cases s <;> rfl

/-! ### Kernel-checked pole data -/

theorem poleA_edges_lt : ∀ p ∈ poleA.edges, p.1 < 25 ∧ p.2 < 25 := by
  decide +kernel

theorem poleN_edges_lt : ∀ p ∈ poleN.edges, p.1 < 7 ∧ p.2 < 7 := by
  decide +kernel

theorem poleA_nodup : (poleA.edges.map (fun p => s(p.1, p.2))).Nodup := by
  decide +kernel

theorem poleN_nodup : (poleN.edges.map (fun p => s(p.1, p.2))).Nodup := by
  decide +kernel

theorem poleA_adj_iff (u v : Fin 25) :
    s(u, v) ∈ dInternalEdges ↔
      ∃ p ∈ poleA.edges, s(u.val, v.val) = s(p.1, p.2) := by
  revert u v
  decide +kernel

theorem poleN_adj_iff (u v : Fin 7) :
    s(u, v) ∈ nInternalEdges ↔
      ∃ p ∈ poleN.edges, s(u.val, v.val) = s(p.1, p.2) := by
  revert u v
  decide +kernel

theorem localAdj_iff (k : CC5DilutionKind) (u v : cc5DilutionLocalVertex k) :
    (cc5DilutionLocalGraph k).Adj u v ↔
      ∃ p ∈ (pole (kb k)).edges, s(locIdx k u, locIdx k v) = s(p.1, p.2) := by
  cases k with
  | active => exact (dGraph_adj_iff u v).trans (poleA_adj_iff u v)
  | neutral =>
    have h1 : nGraphCC5.Adj (u : NVertexCC5) (v : NVertexCC5) ↔
        s((u : NVertexCC5), (v : NVertexCC5)) ∈ nGraphCC5.edgeFinset :=
      (SimpleGraph.mem_edgeFinset.trans (SimpleGraph.mem_edgeSet nGraphCC5)).symm
    rw [nGraphCC5_edgeFinset_eq] at h1
    exact h1.trans (poleN_adj_iff u v)

end CC5DilutionColumnIndex
end SnarkBounds
