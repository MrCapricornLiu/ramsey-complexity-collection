module
public import Ramsey.Transversal.AsymptoticGoal

/-! # Uniform counting on a random reservoir -/
@[expose] public section
noncomputable section
open Real Finset
open scoped Classical BigOperators
namespace Ramsey.Transversal

variable {I V : Type} [Fintype I] [Fintype V]

/-- The two bijections and the sign can be chosen separately at every pair. -/
def Admissible (g : BitsGraph V) (D : I → I → V → V → Prop) : Prop :=
  (∀ i j x y, D i j x y ↔ D j i y x) ∧
    ∀ i j, i ≠ j → ∃ (u v : V ≃ V) (s : Bool),
      ∀ x y, D i j x y → ¬ reservoir g s (u x) (v y)

/-- A sum over both orientations; equal positions do not enter the budget. -/
def Induced (D : I → I → V → V → Prop) (c : ℝ) : Prop :=
  ∀ S : Finset I, (∑ i ∈ S, ∑ j ∈ S, if i = j then 0 else density (D i j)) ≤
    2 * c * bits (Fintype.card V) * S.card

def Plentiful (g : BitsGraph V) (b η c : ℝ) : Prop :=
  ∀ (I : Type) [Fintype I] [Nonempty I], (Fintype.card I:ℝ) ≤ (Fintype.card V:ℝ)^b →
    ∀ D : I → I → V → V → Prop, Admissible g D → Induced D c →
      (Fintype.card V:ℝ)^((1-η)*(Fintype.card I:ℝ)) ≤ (number D:ℝ)

def DenseGoal : Prop :=
  ∀ η c : ℝ, 0 < η → η < 1 → 0 ≤ c → c < threshold η →
    ∃ b : ℝ, 0 < b ∧ ∀ᶠ n : ℕ in Filter.atTop,
      ∀ (V : Type) [Fintype V], Fintype.card V = n →
        (𝔼 g : BitsGraph V, flag (¬ Plentiful g b η c)) ≤ 1/(n:ℝ)

end Ramsey.Transversal
