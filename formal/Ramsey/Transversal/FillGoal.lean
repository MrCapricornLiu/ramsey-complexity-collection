module
public import Ramsey.Mass.Defs

/-! # Local completion on large sublists, under nonuniform label weights -/
@[expose] public section
noncomputable section
open Finset
open scoped Classical
namespace Ramsey.Transversal

variable {V : Type}

def UniformTests (H : V → V → Prop) (K T : ℕ) (δ : ℝ) : Prop :=
  ∀ u v : Fin K ↪ V, Mass.Pseudo (fun i j => H (u i) (v j)) δ T

variable [Fintype V]

def Dist (K : ℕ) (p : V → ℝ) : Prop :=
  (∑ x, p x) = 1 ∧ ∀ x, 0 ≤ p x ∧ p x ≤ 1/(K:ℝ)

structure Fill (D : V → V → Prop) (p q : V → ℝ) (δ : ℝ) where
  W : V → V → ℝ
  R : V → V → ℝ
  lo : ∀ x y, 0 ≤ R x y
  hi : ∀ x y, R x y ≤ 1 - flag (D x y)
  eqn : ∀ x y, W x y = 1 - flag (D x y) + R x y
  cut : ∀ (L : ℝ), 0 ≤ L → ∀ h, Mass.Box h L →
    (∑ x, p x * |∑ y, q y * (h y * (W x y - 1))|) ≤ L*δ

def CanFill (D : V → V → Prop) (K : ℕ) (δ : ℝ) : Prop :=
  ∀ p q : V → ℝ, Dist K p → Dist K q → Nonempty (Fill D p q δ)

def FillGoal : Prop :=
  ∀ {V : Type} [Fintype V] {H D : V → V → Prop} {K T : ℕ} {δ : ℝ},
    1 ≤ K → K ≤ Fintype.card V → 0 < δ → 2 < (T:ℝ)*δ^2 →
    UniformTests H K T δ → (∀ x y, D x y → ¬H x y) → CanFill D K δ

end Ramsey.Transversal
