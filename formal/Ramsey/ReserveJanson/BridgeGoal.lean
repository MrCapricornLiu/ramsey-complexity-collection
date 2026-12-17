module
public import Ramsey.CorePartition.SeedGoal
public import Ramsey.CoreCost.ProjectionGoal

/-! # Converting the posterior estimates into the record conventions -/

@[expose] public section
noncomputable section
open Finset
open scoped Classical BigOperators
namespace Ramsey.ReserveJanson

def CylinderGoal : Prop :=
  ∀ {I V : Type} [Fintype I] [Fintype V] (w : (I → V) → ℝ) (U : Finset I) (x : I → V),
    projection id w U x = CoreCost.cylinder w U x

def MassGoal : Prop :=
  ∀ {k : ℕ} {G : Type} {g : Fin k → G} {E : G → G → Prop},
    (∀ a, ¬ E a a) → (∀ a b, E a b ↔ E b a) → ∀ U : Finset (Fin k),
      (edges (CorePartition.retained g E) U : ℝ) = CoreCost.mass (CorePartition.reserved g E) U

def PowEdgesGoal : Prop :=
  ∀ {k : ℕ} {G : Type} {g : Fin k → G} {E : G → G → Prop},
    (∀ a, ¬ E a a) → (∀ a b, E a b ↔ E b a) → ∀ U : Finset (Fin k),
      (2 : ℝ) ^ edges (CorePartition.retained g E) U =
        (2 : ℝ) ^ CoreCost.mass (CorePartition.reserved g E) U

def ChooseGoal : Prop :=
  ∀ n : ℕ, (2 : ℝ) ^ n.choose 2 = (2 : ℝ) ^ (((n : ℝ) * (n - 1)) / 2)

/-- A retained part of a subprobability law is normalized once, after
all tests. No independence assumption on the tests is used. -/
def NormalizeGoal : Prop :=
  ∀ {I V : Type} [Fintype I] [Fintype V] {q : I → V → ℝ} {W B : CoreCost.Table I V}
    {w : (I → V) → ℝ} {Z p : ℝ} {Good : (I → V) → Prop},
    CoreCost.Data q W B w Z → (∀ x, 0 ≤ w x) → 0 < p →
    p ≤ ∑ x, w x * flag (Good x) →
    ∃ w' : (I → V) → ℝ, Distribution w' ∧
      (∀ x, w' x ≠ 0 → w x ≠ 0 ∧ Good x) ∧ CoreCost.Data q W B w' (Z / p)

end Ramsey.ReserveJanson
