module
public import Ramsey.Critical.Challenge

/-! # When can two complementary inputs be handled by two products?

Here the inputs may be arbitrary Boolean functions. This test isolates
the role of the factor degree hypothesis in the attained price formula.
-/

@[expose] public section
noncomputable section
open scoped Classical
namespace Ramsey.Critical.Complement
open Parity (K Func Point coord V IsProduct)

def inputs {σ : Type} (f : Func σ) : Set (Func σ) := {f, 1-f}

def PairGoal : Prop :=
  ∀ (σ : Type) [Fintype σ] (f : Func σ), f ≠ 0 → f ≠ 1 →
    IsLeast (Prices (inputs f)) 2 ∧
    ∀ w, IsLeast (Counts (inputs f) w) 2 ↔ IsProduct w f ∨ IsProduct w (1-f)

def low : Func (Fin 3) :=
  fun x => if (Finset.univ.filter fun i => x i = true).card ≤ 1 then 1 else 0

def ExampleGoal : Prop :=
  IsLeast (Prices (inputs low)) 2 ∧
  IsLeast (Counts (inputs low) 1) 3 ∧
  IsLeast (Counts (inputs low) 2) 2

end Ramsey.Critical.Complement
