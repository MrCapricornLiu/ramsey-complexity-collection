module
public import Ramsey.Signed.Packing

/-! # Signed tests on multipartite binary relations -/

@[expose] public section
noncomputable section
open scoped Classical BigOperators
open Function Finset Filter
namespace Ramsey.Prune

open Signed

variable {r n : ℕ}

def blend (ω : Bits r n) (P F : Finset (Edge r)) (X : Side r n) : ℝ :=
  (∏ e ∈ P, rowSign ω e X) * ∏ e ∈ F, (1 + rowSign ω e X)

structure Legal (t : ℕ) (P F M : Finset (Edge r)) : Prop where
  force : P ⊆ edges r
  free : F ⊆ edges r
  disj : Disjoint P F
  sub : M ⊆ P
  pack : Packing M
  pos : 1 ≤ M.card
  size : M.card ≤ t
  cover : ∀ e ∈ F, e.1 ∈ center M ∨ e.2 ∈ center M

def Low (ω : Bits r n) (t : ℕ) (f : Side r n → ℝ) : Prop :=
  ∀ P F M, Legal t P F M →
    |𝔼 X, f X * blend ω P F X| ≤ (1/2:ℝ)^(48*t*M.card)

def Killed (ω : Bits r n) (f : Side r n → ℝ) : Prop :=
  ∃ e ∈ edges r, ∀ X, f X ≠ 0 → rowSign ω e X = -1

def Witness (ω : Bits r n) (t : ℕ) (μ : Side r n → ℝ) : Prop :=
  1/2 ≤ 𝔼 X, μ X ∧
  ∀ f : Side r n → ℝ, Low ω t f → Killed ω f →
    |𝔼 X, μ X * f X| ≤ (1/2:ℝ)^(8*t^2)

def WeightGoal : Prop :=
  ∀ (r n t : ℕ) [NeZero n], 8 ≤ t → r ≤ 2^t → ∀ ω : Bits r n,
    Low ω t 1 → ∃ μ, Witness ω t μ

end Ramsey.Prune
