module
public import Ramsey.CoreFlow.TailGoal

/-! # Local observables of a partial sampling law -/

@[expose] public section
noncomputable section
open Finset
open scoped Classical BigOperators
namespace Ramsey.CoreLocal

open CoreCost CoreFlow UniformMatrix

variable {I V : Type}

/-- Function of a prescribed set of coordinates. -/
def On (T : Finset I) (f : (I → V) → ℝ) : Prop :=
  ∀ z z', (∀ i ∈ T, z i = z' i) → f z = f z'

variable [Fintype I]

/-- A fixed orientation counts each pair once. -/
def edges (T : Finset I) : Finset (I × I) :=
  (T ×ˢ T).filter fun e => Fintype.equivFin I e.1 < Fintype.equivFin I e.2

def pairs (W : Table I V) (T : Finset I) (z : I → V) : ℝ :=
  ∏ e ∈ edges T, W e.1 e.2 (z e.1) (z e.2)

def density (p : I → V → ℝ) (z : I → V) := ∏ i, p i (z i)

def growth (h : ℕ) (A : ℝ) := A^(4*h)

variable [Fintype V]

def independent (p : I → V → ℝ) (f : (I → V) → ℝ) : ℝ :=
  ∑ z, density p z * f z

def observe (w : (I → V) → ℝ) (f : (I → V) → ℝ) := ∑ z, w z * f z

/-- Upper estimate requiring no lower bound on the surviving mass. -/
def MarginalGoal : Prop :=
  ∀ {I V : Type} [Fintype I] [Fintype V] {W : Table I V} {k A η D : ℝ}
    {x : I → V} {p : I → V → ℝ} {w : (I → V) → ℝ},
    CoreFlow.Matrix W → 0 ≤ k → 1 ≤ A → 0 ≤ η → 0 ≤ D →
    CutAll W k η D → Flow W k A univ x p w →
    ∀ T : Finset I, T.card ≤ 4 → ∀ f : (I → V) → ℝ,
    On T f → (∀ z, 0 ≤ f z) → (∀ z, f z ≤ 1) →
      observe w f ≤ growth (Fintype.card I) A *
        (independent p (fun z => pairs W T z * f z) + 4096 * Fintype.card I * (η + D*k))

/-- A signed comparison when at most κ of the original probability mass is lost. -/
def SignedGoal : Prop :=
  ∀ {I V : Type} [Fintype I] [Fintype V] {W : Table I V} {k A η D κ : ℝ}
    {x : I → V} {p : I → V → ℝ} {w : (I → V) → ℝ},
    CoreFlow.Matrix W → 0 ≤ k → 1 ≤ A → 0 ≤ η → 0 ≤ D →
    CutAll W k η D → Flow W k A univ x p w → 1 - κ ≤ ∑ z, w z →
    ∀ T : Finset I, T.card ≤ 4 → ∀ f : (I → V) → ℝ,
    On T f → (∀ z, |f z| ≤ 1) →
      |observe w f - independent p (fun z => pairs W T z * f z)| ≤
        κ + 65*(growth (Fintype.card I) A - 1) +
          growth (Fintype.card I) A * ((8192 * Fintype.card I + 24576) * (η + D*k))

end Ramsey.CoreLocal
