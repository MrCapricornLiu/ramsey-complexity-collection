module
public import Ramsey.ReserveJanson.RatesGoal

/-! # The required localisation inside disjoint buckets -/

@[expose] public section
noncomputable section
open Finset Function Filter
open scoped Classical BigOperators
namespace Ramsey.ReserveJanson

/-- All choices may depend on the graph. Position pairs are counted once. -/
def Localized {V : Type} (m : ℕ) (ε δ : ℝ) (E : V → V → Bool) : Prop :=
  ∀ (c : Bool) (R : Forbidden (3*m) V) (e : Fin (3*m) → Fin (bucketSize m) → V),
    Opposite E c R → Covers R → Injective (uncurry e) →
    bucketCost R e ≤ (1+δ) * (m : ℝ)^2 →
    ∃ U : Finset (Fin (3*m)), |(U.card : ℝ) - 2*m| ≤ ε*m ∧
      CoreCost.mass (bucketRates R e) univ - CoreCost.mass (bucketRates R e) U ≤
        ε * (m : ℝ)^2

def LocalGoal : Prop :=
  ∀ ε : ℝ, 0 < ε → ε ≤ 1 → ∃ δ : ℝ, 0 < δ ∧
    ∀ η : ℝ, 0 < η → ∀ᶠ m : ℕ in atTop,
      (𝔼 g : BitsGraph (Fin m → Bool), flag (¬ Localized m ε δ (edge g))) ≤ η

end Ramsey.ReserveJanson
