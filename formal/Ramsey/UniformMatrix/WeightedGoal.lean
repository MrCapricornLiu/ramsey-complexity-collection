module
public import Ramsey.UniformMatrix.AllGoal

/-! # Weighted tests, relabeled lists and one change of a prediction -/

@[expose] public section
noncomputable section
open Finset
open scoped Classical BigOperators
namespace Ramsey.UniformMatrix

variable {X V : Type} [Fintype X]

/-- Probability vector with a bound on every atom. -/
structure Dist (p : X → ℝ) (k : ℝ) : Prop where
  mass : ∑ x, p x = 1
  nonneg : ∀ x, 0 ≤ p x
  atom : ∀ x, p x ≤ k

def deviation (W : X → X → ℝ) (p f : X → ℝ) (y : X) : ℝ :=
  ∑ x, p x * f x * (W x y - 1)

/-- Tests average over the first variable. Both a cardinality bound and a
weighted mean bound are available for the second variable. -/
def Cut (W : X → X → ℝ) (k η D : ℝ) : Prop :=
  ∀ p : X → ℝ, Dist p k → ∀ f : X → ℝ, (∀ x, |f x| ≤ 1) →
    (#{y | η < |deviation W p f y|} : ℝ) ≤ D ∧
      ∀ q : X → ℝ, Dist q k → (∑ y, q y * |deviation W p f y|) ≤ η + D*k

def weight (R M : X → X → Prop) (x y : X) : ℝ := 1 - flag (R x y) + flag (M x y)

def BothCuts (W : X → X → ℝ) (L ρ : ℝ) : Prop :=
  ∀ k : ℝ, 0 ≤ k →
    Cut W k (ρ + 2*L*k) (2*L) ∧
    Cut (fun x y => W y x) k (ρ + 2*L*k) (2*L)

/-- The list maps are independent injections into the same graph. Equal
images can be forbidden on an arbitrary subset of their occurrences. -/
def Weighted (g : BitsGraph V) (c : Bool) (n : ℕ) (a : ℝ) : Prop :=
  ∀ (X : Type) [Fintype X] (u v : X ↪ V) (R : X → X → Prop),
    (∀ x y, R x y → u x = v y ∨ edge g (u x) (v y) ≠ c) →
      ∃ M : X → X → Prop, (∀ x y, M x y → u x ≠ v y ∧ edge g (u x) (v y) = c) ∧
        ∀ b : ℝ, a ≤ b →
          BothCuts (weight R M) ((n:ℝ)^b) ((n:ℝ)^(-b/8) + 1/(n:ℝ)^b)

def WeightedGoal : Prop :=
  ∀ a : ℝ, 0 < a → ∀ᶠ n : ℕ in Filter.atTop,
    ∀ (V : Type) [Fintype V], Fintype.card V = n →
      (𝔼 g : BitsGraph V, flag (¬ ∀ c, Weighted g c n a)) ≤ (n:ℝ)^(-a/8)

def predict (p f : X → ℝ) : ℝ := ∑ x, p x * f x

def normal (W : X → X → ℝ) (p : X → ℝ) (y : X) : ℝ := ∑ x, p x * W x y

/-- The zero-normalizer case has zero output by the convention for real division. -/
def update (W : X → X → ℝ) (p : X → ℝ) (y x : X) : ℝ :=
  p x * W x y / normal W p y

def change (W : X → X → ℝ) (p f : X → ℝ) (y : X) : ℝ :=
  predict (update W p y) f - predict p f

/-- The second argument is sampled according to q. A new prediction over
the first argument uses the normalized W-weighted distribution. -/
def PredictionGoal : Prop :=
  ∀ {X : Type} [Fintype X] {W : X → X → ℝ} {k η D A : ℝ},
    (∀ x y, 0 ≤ W x y) → Cut W k η D → 0 ≤ A →
    ∀ p : X → ℝ, Dist p k → ∀ f : X → ℝ, (∀ x, |f x| ≤ A) →
      (#{y | 2*A*η < |change W p f y|} : ℝ) ≤ 2*D ∧
        ∀ q : X → ℝ, Dist q k → (∑ y, q y * |change W p f y|) ≤ 2*A*(η + D*k)

end Ramsey.UniformMatrix
