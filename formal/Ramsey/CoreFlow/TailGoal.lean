module
public import Ramsey.CoreFlow.Goal

/-! # Control of posterior normalizers evaluated along successful paths -/

@[expose] public section
noncomputable section
open scoped Classical BigOperators
open Function Finset Filter
namespace Ramsey.CoreFlow

open CoreCost UniformMatrix

variable {I V : Type}

def event [Fintype I] [Fintype V] (w : (I → V) → ℝ) (E : (I → V) → Prop) : ℝ :=
  ∑ x, w x * flag (E x)

/-- A bound for any list of prescribed past coordinate sets. Different choices
of m, r and R can be used on the same law. -/
def TailGoal : Prop :=
  ∀ (I V : Type) [Fintype I] [Fintype V] (W : Table I V) (k A η D : ℝ), Matrix W →
    (∀ i j u v, W i j u v = 0 ∨ 1 ≤ W i j u v) →
    0 ≤ k → 0 ≤ η → 0 ≤ D → CutAll W k η D →
    ∀ (x : I → V) (p : I → V → ℝ) (w : (I → V) → ℝ), Flow W k A univ x p w →
    ∀ (m R : ℝ) (r : ℕ), 1 ≤ R →
      (∀ j, Dist (p j) k) → (∀ j v, 2 * p j v * (2:ℝ)^m ≤ R*k) →
    ∀ L : Finset (I × Finset I), (∀ a ∈ L, a.1 ∉ a.2) →
      event w (fun z => ∃ a ∈ L, ¬Normal p W m (R*(1+η)^Fintype.card I*2^r) z a.2 a.1) ≤
        L.card * ((Fintype.card I:ℝ) * (D*k))^(r+1)

/-- Exact compatibility and density. A line can only be reached by its
unique sequence of choices of the coordinates. -/
def DataGoal : Prop :=
  ∀ (I V : Type) [Fintype I] [Fintype V] (W B : Table I V) (k A : ℝ), Matrix W →
    1 ≤ A → (∀ x : I → V, Kernel (sample B x)) →
    (∀ i j u v, W i j u v ≠ 0 → W i j u v = (2:ℝ)^(B i j u v)) →
    ∀ (x : I → V) (p : I → V → ℝ) (w : (I → V) → ℝ), Flow W k A univ x p w →
      (∀ z, 0 ≤ w z) ∧ (∑ z, w z) ≤ 1 ∧ Data p W B w (A^((Fintype.card I)^2))

end Ramsey.CoreFlow
