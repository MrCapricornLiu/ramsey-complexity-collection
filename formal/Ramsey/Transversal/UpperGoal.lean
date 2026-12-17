module
public import Ramsey.Transversal.DenseGoal

/-! # Expensive tests on oriented tables -/
@[expose] public section
noncomputable section
open Finset Real
open scoped Classical BigOperators
namespace Ramsey.Transversal

variable {I V : Type} [Fintype I] [Fintype V]

/-- The index i pays for the test from i to j. -/
def Oriented (H : I → I → V → V → Prop) : Prop :=
  ∀ i j x y, H i j x y → i ≠ j ∧ ∀ u v, ¬H j i u v

def Outgoing (H : I → I → V → V → Prop) (c ε : ℝ) : Prop :=
  ∀ i, (∑ j, density (H i j)) ≤ (2*c - ε) * bits (Fintype.card V) ∧
    (#{j | ∃ x y, H i j x y}:ℝ) ≤ 2 * bits (Fintype.card V)

def load (H : I → I → V → V → Prop) (x : I → V) (S : Finset I) : ℝ :=
  ∑ i ∈ S, ∑ j ∈ S, flag (H i j (x i) (x j))

def Expensive (H : I → I → V → V → Prop) (a : ℝ) : Prop :=
  ∀ x, (∀ S, load H x S ≤ S.card * bits (Fintype.card V) +
      Fintype.card I + bits (Fintype.card V)) →
    a * Fintype.card I * bits (Fintype.card V) + Fintype.card I + bits (Fintype.card V) <
      load H x univ

def challenge (H : I → I → V → V → Prop) (g : BitsGraph V) (s : Bool)
    (i j : I) (x y : V) : Prop :=
  i ≠ j ∧ (x = y ∨ ((H i j x y ∨ H j i y x) ∧ edge g x y ≠ s))

/-- Both random estimates are for a fixed template. -/
def MomentGoal : Prop :=
  ∀ {I V : Type} [Fintype I] [Fintype V] (s : Bool) (a : ℝ)
    (H : I → I → V → V → Prop), 1 < Fintype.card V → Oriented H → Expensive H a →
    (𝔼 g, flag (¬ (number (challenge H g s):ℝ) <
      (Fintype.card V:ℝ)^((1-a)*(Fintype.card I:ℝ)))) ≤ 1/(Fintype.card V:ℝ)

def CostGoal : Prop :=
  ∀ {I V : Type} [Fintype I] [Fintype V] (s : Bool) {c ε : ℝ}
    (H : I → I → V → V → Prop), 1 < Fintype.card V → 0 < ε →
    8 ≤ ε * Fintype.card V →
    (Fintype.card I:ℝ) / Fintype.card V ≤ ε * bits (Fintype.card V) / 4 →
    Oriented H → Outgoing H c ε →
    (𝔼 g, flag (¬ Induced (challenge H g s) c)) ≤
      (Fintype.card I:ℝ)^2 * exp (-(ε^2*(Fintype.card V:ℝ)^2/512))

def TemplateGoal : Prop :=
  ∀ a c : ℝ, 0 < a → (a ≤ 1/2 ∨ a = 1) → threshold a < c →
    ∃ ε A : ℝ, 0 < ε ∧ 0 < A ∧ ∀ᶠ n : ℕ in Filter.atTop,
      ∀ (V : Type) [Fintype V], Fintype.card V = n →
        ∃ (I : Type) (_inst : Fintype I) (_ : Nonempty I) (H : I → I → V → V → Prop),
          Fintype.card I ≤ A * bits n ∧ Oriented H ∧ Outgoing H c ε ∧ Expensive H a

def Obstruction (g : BitsGraph V) (s : Bool) (a c A : ℝ) : Prop :=
  ∃ (I : Type) (_inst : Fintype I) (_ : Nonempty I) (D : I → I → V → V → Prop),
    Fintype.card I ≤ A * bits (Fintype.card V) ∧
    (∀ i j x y, D i j x y ↔ D j i y x) ∧
    (∀ i j x y, D i j x y → i ≠ j ∧ ¬ reservoir g s x y) ∧
    Induced D c ∧ (number D:ℝ) < (Fintype.card V:ℝ)^((1-a)*(Fintype.card I:ℝ))

def UpperGoal : Prop :=
  ∀ a c : ℝ, 0 < a → (a ≤ 1/2 ∨ a = 1) → threshold a < c →
    ∃ A : ℝ, 0 < A ∧ ∀ᶠ n : ℕ in Filter.atTop,
      ∀ (V : Type) [Fintype V], Fintype.card V = n →
        (𝔼 g : BitsGraph V, flag (¬ ∀ s, Obstruction g s a c A)) ≤ 4/(n:ℝ)

end Ramsey.Transversal
