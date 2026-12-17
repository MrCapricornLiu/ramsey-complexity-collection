module
public import Ramsey.ReserveJanson.BucketGoal

/-! # Approximating all position densities with disjoint buckets -/

@[expose] public section
noncomputable section
open Finset Function Filter
open scoped Classical BigOperators
namespace Ramsey.ReserveJanson

variable {V : Type} {k q : ℕ}

def chosen (R : Forbidden k V) (i j : Fin k) (u v : V) : Prop :=
  (i < j ∧ R i j u v) ∨ (j < i ∧ R j i v u)

def bucketRates (R : Forbidden k V) (e : Fin k → Fin q → V) (i j : Fin k) : ℝ :=
  𝔼 u, 𝔼 v, flag (blocked R e i j u v)

def globalRates [Fintype V] (R : Forbidden k V) (i j : Fin k) : ℝ :=
  (∑ x : V × V, flag (x.1 ≠ x.2 ∧ chosen R i j x.1 x.2)) /
    ((Fintype.card V : ℝ) * (Fintype.card V - 1))

def RatesGoal : Prop :=
  ∀ {k q : ℕ} {V : Type} [Fintype V] (R : Forbidden k V) (e : Fin k → Fin q → V),
    CoreCost.Kernel (bucketRates R e) ∧ CoreCost.Kernel (globalRates R) ∧
    CoreCost.mass (bucketRates R e) univ = bucketCost R e ∧
    CoreCost.mass (globalRates R) univ =
      volume R / ((Fintype.card V : ℝ) * (Fintype.card V - 1))

/-- The error of a single pair is controlled directly by its second
moment. The injective maps need only have disjoint ranges. -/
def VarianceGoal : Prop :=
  ∀ {V : Type} [Fintype V] [DecidableEq V] {q : ℕ} (a b : Fin q → V) (f : V → V → ℝ),
    0 < q → Injective a → Injective b → (∀ u v, a u ≠ b v) →
    (∀ x y, 0 ≤ f x y) → (∀ x y, f x y ≤ 1) →
    let B := fun σ : Equiv.Perm V => 𝔼 u, 𝔼 v, f (σ (a u)) (σ (b v))
    (𝔼 σ, (B σ - (𝔼 τ, B τ))^2) ≤ 8 / q

def ApproxGoal : Prop :=
  ∀ {k q : ℕ} {V : Type} [Fintype V] [DecidableEq V] {a : ℝ} (R : Forbidden k V),
    0 < q → k * q ≤ Fintype.card V → 0 < a → 8 / (q : ℝ) ≤ a^2 →
    ∃ e : Fin k → Fin q → V, Injective (uncurry e) ∧
      (∑ i, ∑ j, |globalRates R i j - bucketRates R e i j|) ≤ a * (k : ℝ)^2

def RatesLimitGoal : Prop :=
  ∀ {ε : ℝ}, 0 < ε → ∀ᶠ m : ℕ in atTop,
    ∀ {V : Type} [Fintype V] [DecidableEq V] {q : ℕ} (R : Forbidden (3*m) V),
      Fintype.card V = 2^m → 3*m*q ≤ 2^m → 2^m ≤ 6*m*q →
      ∃ e : Fin (3*m) → Fin q → V, Injective (uncurry e) ∧
        (∑ i, ∑ j, |globalRates R i j - bucketRates R e i j|) ≤ ε * (m : ℝ)^2

end Ramsey.ReserveJanson
