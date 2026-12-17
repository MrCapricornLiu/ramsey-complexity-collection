module
public import Ramsey.Transversal.TotalGoal
public import Ramsey.Model
public import Ramsey.Robust

/-! # Numbers of original binary Ramsey clauses -/
@[expose] public section
noncomputable section
open Finset BinaryRamsey
open scoped Classical BigOperators
namespace Ramsey.Transversal

/-- Every prescribed selector below C. At least one selector below 2C. -/
def SmallFamilies {m : ℕ} (G : SimpleGraph (Vertex m)) (C : ℝ) : Prop :=
  ∀ U : Finset (Clause m), (∀ X ∈ U, IsInput G X) →
    ((U.card:ℝ) ≤ C*m^2*((2:ℝ)^m)^2 →
      ∀ s : Bool, ∃ a : Assignment m, a none = s ∧ ∀ X ∈ U, Sat a X) ∧
    ((U.card:ℝ) ≤ 2*C*m^2*((2:ℝ)^m)^2 →
      ∃ a : Assignment m, ∀ X ∈ U, Sat a X)

def ClauseGoal : Prop :=
  ∀ C : ℝ, 0 ≤ C → C < 1/8 → ∀ᶠ m : ℕ in Filter.atTop,
    (𝔼 G : SimpleGraph (Vertex m),
      flag (¬∀ u : Equiv.Perm (Vertex m), SmallFamilies (reindex u G) C)) ≤ 1/(m:ℝ)

end Ramsey.Transversal
