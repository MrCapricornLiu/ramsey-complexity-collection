module
public import Ramsey.Critical.Challenge

/-! # Critical exponents in column and function form

For a space of functions on the Boolean cube take any ordered basis as the
rows of a matrix. Its columns are indexed by points of the cube. Compare
the codimension of subspaces missing every column with the number of
distinct tests from the space needed to cover the cube.
-/

@[expose] public section
noncomputable section
open scoped Classical
open Module Submodule
namespace Ramsey.Critical
open Parity (K Func Point Space)

variable {σ : Type}

def TestNumbers (I : Space σ) : Set ℕ :=
  {n | ∃ T : Finset (Func σ), Tests T I ∧ T.card = n}

def ColumnNumbers {ι : Type} {I : Space σ} (b : Basis ι K I) : Set ℕ :=
  {n | ∃ W : Submodule K (ι → K),
    (∀ x : Point σ, (fun i => (b i).val x) ∉ W) ∧ finrank K ((ι → K) ⧸ W) = n}

def ColumnGoal : Prop :=
  ∀ (σ : Type) [Fintype σ] (I : Space σ) (ι : Type) [Fintype ι]
    (b : Basis ι K I) (n : ℕ),
    (IsLeast (TestNumbers I) n ↔ IsLeast (ColumnNumbers b) n)

def CoverGoal : Prop :=
  ∀ (σ : Type) [Fintype σ] (I : Space σ),
    (∀ x, ∃ f ∈ I, f x ≠ 0) →
    ∃ n, 1 ≤ n ∧ n ≤ finrank K I ∧ IsLeast (TestNumbers I) n ∧
      ∀ (ι : Type) [Fintype ι] (b : Basis ι K I), IsLeast (ColumnNumbers b) n

end Ramsey.Critical
