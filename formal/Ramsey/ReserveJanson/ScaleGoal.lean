module
public import Ramsey.ReserveJanson.StorageGoal

/-! # Asymptotic balance of the projection estimate and encoding length -/

@[expose] public section
noncomputable section
open Real Filter
open scoped Classical BigOperators
namespace Ramsey.ReserveJanson

def fullSize (m : ℕ) (C : ℝ) (d : ℕ) : ℝ := 2 ^ m / (C * (m : ℝ) ^ d)

def cutoff (m : ℕ) (τ : ℝ) : ℕ := ⌊τ * (m : ℝ)⌋₊

def factor (m : ℕ) (lam τ : ℝ) : ℝ := (2 : ℝ) ^ (-(1 - 2 * lam - τ) * (m : ℝ))

def largeError (m : ℕ) (γ : ℝ) : ℝ := (2 : ℝ) ^ (-γ * (m : ℝ) ^ 2)

def tolerance (m : ℕ) (ζ : ℝ) : ℝ := (2 : ℝ) ^ ((-2 + ζ / 3) * (m : ℝ))

/-- For sufficiently large m the minimum local size and the combined size
lower bounds in the application suffice for the finite projection estimate. -/
def GrowthGoal : Prop :=
  ∀ (C : ℝ) (d : ℕ) (lam τ γ ζ : ℝ), 0 < C → 0 < τ → 2 * lam + τ < 1 / 3 →
    0 < γ → 0 < ζ → ∀ᶠ m : ℕ in atTop,
      2 ≤ cutoff m τ ∧ 0 < fullSize m C d ∧
      (2 : ℝ) ^ cutoff m τ ≤ factor m lam τ * (2 : ℝ) ^ ((1 - 2 * lam) * (m : ℝ)) ∧
      (↑(3 * m : ℕ) : ℝ) * factor m lam τ ≤ 1 / 2 ∧
      budget (3 * m) (fullSize m C d) (factor m lam τ) (largeError m γ) ≤ tolerance m ζ

/-- Any bucket width and alphabet meeting the displayed bounds suffice. -/
def FadesGoal : Prop :=
  ∀ (ζ : ℝ) (q L : ℕ → ℕ), 0 < ζ → ζ < 1 →
    (∀ᶠ m : ℕ in atTop, 3 * m * q m ≤ 2 ^ m ∧ (2 : ℝ) ^ (ζ * (m : ℝ)) ≤ L m) →
    Tendsto (fun m => (2 : ℝ) ^ bitCount m (3 * m) (q m) (L m) *
      exp (-1 / (2 * tolerance m ζ))) atTop (nhds 0)

/-- Uniform over the underlying sample space, readouts and candidate maps.
The admissibility test uses the finite seed and projection hypotheses. -/
def SimultaneousGoal : Prop :=
  ∀ (C : ℝ) (d : ℕ) (lam τ γ ζ : ℝ) (q L : ℕ → ℕ),
    0 < C → 0 < τ → 2 * lam + τ < 1 / 3 → 0 < γ → 0 < ζ → ζ < 1 →
    (∀ᶠ m : ℕ in atTop, 3 * m * q m ≤ 2 ^ m ∧ (2 : ℝ) ^ (ζ * (m : ℝ)) ≤ L m) →
    ∀ ε : ℝ, 0 < ε → ∀ᶠ m : ℕ in atTop,
    ∀ (D : Layout m (3 * m) (q m))
      (left right : Header m (3 * m) (q m) → Fin (3 * m) × Fin (3 * m) →
        Fin (q m) → Option (Fin (L m))), Compatible (q m) (L m) D left right →
    ∀ (J Ω B : Type) [Fintype J] [DecidableEq J] [Fintype Ω] [Fintype B] [DecidableEq B]
      (X : Book D → Type) [∀ a, Fintype (X a)]
      (F : Book D → Finset (Fin (3 * m) × Fin (3 * m)))
      (key : Book D → Fin (3 * m) × Fin (3 * m) → Fin (q m) → Fin (q m) → B)
      (v : ∀ a, X a → Fin (3 * m) → Fin (q m)) (read : Book D → Ω ≃ (B → Bool)),
      (𝔼 ω, flag (∃ a, Certified J (L m) (F a) (key a) (v a) (cutoff m τ)
        (fullSize m C d) (factor m lam τ) (largeError m γ) ∧
        Miss (reserved (F a) (key a) (v a)) (read a ω))) ≤ ε

end Ramsey.ReserveJanson
