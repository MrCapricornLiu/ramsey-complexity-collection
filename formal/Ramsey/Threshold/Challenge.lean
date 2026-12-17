module
public import Mathlib

/-! # Two finite biased-cube inequalities for erasure events

The first concerns arbitrary influences, the second the inside
boundary of an increasing Boolean event. The constants must be
absolute, independent of the index set and of the bias in the
specified range.
-/

@[expose] public section
noncomputable section
open scoped Classical
namespace Ramsey.Threshold

variable {I : Type} [Fintype I]

def mass (p : ℝ) (b : Bool) : ℝ := if b then p else 1-p

def weight (p : ℝ) (x : I → Bool) : ℝ := ∏ i, mass p (x i)

def avg (p : ℝ) (f : (I → Bool) → ℝ) : ℝ := ∑ x, weight p x * f x

def bit (b : Bool) : ℝ := if b then 1 else 0

def prob (p : ℝ) (f : (I → Bool) → Bool) : ℝ := avg p (fun x => bit (f x))

variable [DecidableEq I]

def influence (p : ℝ) (f : (I → Bool) → Bool) (i : I) : ℝ :=
  avg p (fun x => |bit (f (Function.update x i true)) - bit (f (Function.update x i false))|)

def inside (f : (I → Bool) → Bool) (x : I → Bool) : ℝ :=
  ∑ i, (bit (f x) - bit (f (Function.update x i false)))

def InfluenceGoal : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∀ (I : Type) [Fintype I] [DecidableEq I]
      (p : ℝ) (f : (I → Bool) → Bool) (b : ℝ),
      0 < p → p < 1 → 0 < b → (∀ i, influence p f i ≤ b) →
      c * prob p f * (1 - prob p f) * Real.log (1/b) ≤ ∑ i, influence p f i

def BoundaryGoal : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∀ (I : Type) [Fintype I] [DecidableEq I]
      (p : ℝ) (f : (I → Bool) → Bool) (d : ℝ),
      1/2 ≤ p → p < 1 → Monotone f → 0 ≤ d →
      (∀ x, 0 < inside f x → d ≤ inside f x) → prob p f ≤ 1/2 →
      c * Real.sqrt d * prob p f * Real.sqrt (-Real.log (prob p f)) ≤ avg p (inside f)

end Ramsey.Threshold
