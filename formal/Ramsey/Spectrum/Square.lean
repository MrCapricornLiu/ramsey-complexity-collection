module
public import Ramsey.Spectrum.Bounds

/-! # A square interpolation matrix with prescribed failing characteristics -/

@[expose] public section
noncomputable section
open scoped Classical BigOperators
open Finset Function
namespace Ramsey.Spectrum


/-- Exactly as many points as monomials, including the constant. -/
def SquareGoal : Prop :=
  ∀ (b l : ℕ) (D : Finset ℕ), Fits b l D →
    ∃ A : Finset (Vert b), A.card = dim b l ∧ ∀ (F : Type) [Field F],
      Determines (rm F l) (A : Set (Vert b)) ↔ ∀ d ∈ D, (d:F) ≠ 0

end Ramsey.Spectrum
