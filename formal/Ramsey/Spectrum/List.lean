module
public import Ramsey.Spectrum.Bounds

/-! # Prescribing the exact set of failing prime characteristics -/

@[expose] public section
noncomputable section
open scoped Classical
namespace Ramsey.Spectrum

def PrimeList (b : ℕ) (P : Finset ℕ) : Prop :=
  ∀ p ∈ P, Nat.Prime p ∧ p < 2^b

def PrimeGoal : Prop :=
  ∀ b : ℕ, 1024 ≤ b →
    ∃ n : ℕ, dim b (b/32) ≤ (2*b)^14*n ∧
    (∃ P : Finset ℕ, P.card = n ∧ PrimeList b P) ∧
    ∀ P : Finset ℕ, P.card ≤ n → PrimeList b P →
    ∀ (m a : ℕ) (e : Fin a ⊕ Fin b ≃ Fin m) (p : Positions m → Vert a),
      Function.Injective p → ∀ i j : Positions m, i < j →
      ∃ (A : Set (Vert b)) (g : RG m),
        Star (sampled (alwaysOn (Positions m)) (restrictRows (embedLabel e p) g))
          i j (fun _ => false) A ∧
        ∀ (F : Type) [Field F], Tested F e p g ↔ ringChar F ∉ P

end Ramsey.Spectrum
