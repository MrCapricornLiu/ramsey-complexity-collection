module
public import Ramsey.CellDag.Demand
public import Ramsey.Near.Inputs
public import Ramsey.Local.Dag

/-! # The precomputed unions of original cylinders -/

@[expose] public section
noncomputable section
open scoped Classical BigOperators
open Function Finset Filter
namespace Ramsey.CellDag

open Local Local.Search BinaryRamsey

abbrev Rows {m : ℕ} (g : RG m) (n : ℕ) :=
  Prefix (ramseyInputs (Positions m) (ZMod 2) g) (degree m) n

variable {m n : ℕ} {g : RG m}

def Stored (L : Rows g n) (S : Set (Assignment m)) : Prop :=
  ∃ D, L.Has D ∧ ∀ x ∈ S, falsifies D x

def Cached (R : Finset (Position m)) (L : Rows g n)
    (H : Pairs m → Fin 3 → Local.Point m → Bool → Prop) : Prop :=
  (∀ i j, Stored L {x | H i j (readPair i x) (x none)}) ∧
  (∀ x, ∃ i j, H i j (readPair i x) (x none)) ∧
  ∀ i : Pairs m, i.1.1 ∈ R ∨ i.1.2 ∈ R → ∀ z c, Bad g c z → ∃ j, H i j z c

def BatchGoal : Prop :=
  ∀ m : ℕ, 32 ≤ m → Volumes m → ∀ g : RG m, ∀ U : Finset (Near.Idx m), Near.Covers g U →
    ∀ R : Finset (Position m),
    ∃ (n : ℕ) (L : Rows g n) (H : Pairs m → Fin 3 → Local.Point m → Bool → Prop),
      n ≤ 2*U.card + 2*R.card*(3*m)*(2^m)^2 ∧ Cached R L H

end Ramsey.CellDag
