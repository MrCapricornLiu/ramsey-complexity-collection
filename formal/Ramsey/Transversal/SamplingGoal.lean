module
public import Ramsey.Transversal.OrderGoal
public import Ramsey.Transversal.FillGoal

/-! # Counting transversals from adaptive two-list completion -/
@[expose] public section
noncomputable section
open Finset Real
open scoped Classical BigOperators
namespace Ramsey.Transversal

variable {I V : Type} [Fintype I] [Fintype V]

/-- Entropy uses natural logarithms. The size parameter m itself is in bits.
The numbers U, δ and ρ are an atom cap before normalization, a cut error
after normalization, and a maximum scalar error for one step. -/
structure Control (n k K : ℕ) (m κ δ ρ U : ℝ) : Prop where
  many : 1 < n
  positions : 1 ≤ k
  bits : m * log 2 = log n
  m_one : 1 ≤ m
  small : 1 / m ≤ κ/64
  floor : -log κ ≤ κ/64 * log n
  pos : 0 < κ
  le : κ ≤ 1
  size : 1 ≤ K
  prec : 0 < δ
  tol : 0 < ρ
  start : 1 / (n:ℝ) ≤ U
  cap : U ≤ κ / K
  slope : (1-κ/8) * log n ≤ log (n * U)
  drift : k * ρ ≤ κ/128
  bonus : k * (2/(m*κ) * (k*ρ+4*δ)) ≤ κ/32

def defect (k : ℕ) (m κ δ ρ : ℝ) : ℝ :=
  k * Real.exp (-(κ^2*m/1024)) + k * (32*(k:ℝ)^2*δ/ρ)

def density (D : V → V → Prop) : ℝ :=
  𝔼 x, 𝔼 y, flag (D x y)

def Solution (D : I → I → V → V → Prop) (x : I → V) : Prop :=
  ∀ i j, i ≠ j → ¬ D i j (x i) (x j)

def number (D : I → I → V → V → Prop) : ℕ := #{x | Solution D x}

/-- Cost normalized to the priority units. -/
def charges (D : I → I → V → V → Prop) (m : ℝ) (i j : I) : ℝ :=
  if i = j then 0 else 2/m * density (D i j)

def SamplingGoal : Prop :=
  ∀ {I V : Type} [Fintype I] [Fintype V] [Nonempty I] [Nonempty V]
    (D : I → I → V → V → Prop) {K : ℕ} {m κ η δ ρ U : ℝ},
    Control (Fintype.card V) (Fintype.card I) K m κ δ ρ U →
    (∀ i j x y, D i j x y ↔ D j i y x) → (∀ i j, i ≠ j → CanFill (D i j) K δ) →
    Plan (charges D m) κ η →
    (1 - η - defect (Fintype.card I) m κ δ ρ) * Fintype.card I *
      log (Fintype.card V) ≤ log ((number D:ℝ)+1)

end Ramsey.Transversal
