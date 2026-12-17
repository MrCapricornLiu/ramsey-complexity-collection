module
public import Ramsey.Palette.MaximumChallenge

/-! # The entire support profile for ordinary regular resolution trees -/

@[expose] public section
noncomputable section
open Filter Function BinaryRamsey
open Ramsey.Palette Ramsey.Palette.Maximum
open scoped Classical

namespace Ramsey.TreeProfile

/-- Only the actual singleton-pivot, read-once resolution rule and the
original input clauses are allowed. Both subtrees count towards the cost. -/
def costs {m : ℕ} (p : Names m) : Set ℕ :=
  {n | ∃ height, Branch.LiteralTree (instanceGraph p) ∅ ∅ height n}

/-- The prefix stage is needed only strictly below the number of parts. -/
def UpperGoal : Prop :=
  ∀ m : ℕ, 8 ≤ m → ∀ L : ℕ, L < 2^partBits m →
    ∀ p : Names m, p.support.card ≤ L →
      ∃ n ≤ 2^(32*(m + L*(partBits m+1))),
        ∃ height, Branch.LiteralTree (instanceGraph p) ∅ ∅ height n

def smallScale (m L : ℕ) : ℝ :=
  (m:ℝ) + (min L (2^partBits m) : ℕ) * Real.logb 2 m

def exponent (m L : ℕ) : ℝ :=
  if L ≤ 2*(2^partBits m)^2 then smallScale m L else (m:ℝ)*Real.logb 2 L

/-- Existence and attainment of the maximum of minima, with a single
involution for the lower bound at each budget. -/
def Profile (m L : ℕ) (ε C : ℝ) : Prop :=
  let best := {n | ∃ p : Names m, p.support.card ≤ L ∧ IsLeast (costs p) n}
  (∀ p : Names m, p.support.card ≤ L → (costs p).Nonempty) ∧
  (∃ p : Names m, Involutive p ∧ p.support.card ≤ L ∧
    ∀ n ∈ costs p, (2:ℝ)^(ε * exponent m L) ≤ (n:ℝ)) ∧
  ∃ n, IsGreatest best n ∧
    (2:ℝ)^(ε * exponent m L) ≤ (n:ℝ) ∧ (n:ℝ) ≤ (2:ℝ)^(C * exponent m L)

def Goal : Prop :=
  ∃ ε C : ℝ, 0 < ε ∧ 0 < C ∧
    ∀ᶠ m : ℕ in atTop, ∀ L : ℕ, L ≤ 2^m → Profile m L ε C

end Ramsey.TreeProfile
