module
public import Ramsey.Channel.Levels
public import Ramsey.Grading

/-! # Two weight estimates for the binary Reed--Muller code -/

@[expose] public section
noncomputable section
open scoped Classical BigOperators
open Finset Function Module Submodule
namespace Ramsey.Window
open Channel (Code K Growth)

def cutoff (n : ℕ) : ℝ :=
  (2:ℝ)^n * Real.exp (-100 * Real.sqrt (n * Real.log n))

def SupportGoal : Prop :=
  ∀ᶠ n : ℕ in Filter.atTop,
    ∀ (ι : Type) [Fintype ι] [DecidableEq ι], Fintype.card ι = n →
    ∀ r, 2*r ≤ n → Growth (rm (β:=ι) K r) (cutoff n) ((n:ℝ)^6)

def W (m : ℕ) : ℕ := 2^m * m^3

def wt {I : Type} [Fintype I] (z : I → K) : ℕ := (univ.filter fun i => z i ≠ 0).card

def light {I : Type} [Fintype I] (C : Code I) (b : ℕ) : Set (I → K) :=
  {z | z ∈ C ∧ wt z ≤ b}

def LightGoal : Prop :=
  ∀ᶠ m : ℕ in Filter.atTop,
    ∀ (ι : Type) [Fintype ι] [DecidableEq ι], Fintype.card ι = 2*m →
    ∀ r, r ≤ m → (light (rm (β:=ι) K r) (2*W m + 2^m)).ncard ≤ 2^(2^m/8)

end Ramsey.Window
