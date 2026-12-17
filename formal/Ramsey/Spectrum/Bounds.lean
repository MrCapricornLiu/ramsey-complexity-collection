module
public import Ramsey.Spectrum.Challenge

/-! # Size of the list in the star construction -/

@[expose] public section
noncomputable section
open scoped Classical BigOperators
open Finset
namespace Ramsey.Spectrum

/-- Count of squarefree monomials. -/
def dim (b l : ℕ) : ℕ := ∑ i ∈ range (l+1), b.choose i

def CapGoal : Prop :=
  ∀ (b l t : ℕ), l < b → 2 ≤ t →
    ∀ (ι : Type) [DecidableEq ι] (i j : ι), i ≠ j →
    ∀ (H : Family ι (Vert b)) (z : Vert b) (A : Set (Vert b)), Star H i j z A →
      (∀ S : Finset ι, S.card ≤ t → Regular (rm ℚ l) H S) →
      ∃ E : Finset ℕ, E.card < dim b l ∧ (∀ p ∈ E, Nat.Prime p) ∧
      ∀ (F : Type) [Field F], ringChar F ∉ E →
        ∀ S : Finset ι, S.card ≤ t → Regular (rm F l) H S

/-- A polynomial fraction of all monomials can be used to prescribe
arbitrary b-bit exceptional primes. -/
def ManyGoal : Prop :=
  ∀ b : ℕ, 1024 ≤ b → ∃ n : ℕ, dim b (b/32) ≤ (2*b)^14*n ∧
    ∀ D : Finset ℕ, D.card ≤ n → (∀ d ∈ D, 0 < d ∧ d < 2^b) → Fits b (b/32) D

end Ramsey.Spectrum
