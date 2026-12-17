module
public import Ramsey.Unary.Targets

/-! # Clique lists with density scaled by list size -/
@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical
namespace Ramsey.Unary

def ListsHard {ι V : Type} [Fintype ι] [Fintype V] (A : ι → V → Prop)
    (q : ℕ) (s : ℝ) (R : V → V → Prop) : Prop :=
  (¬ ∃ x, (grid R A).K univ x) ∧ Hard R A q s

/-- This includes k disjoint blocks of a vertices. The lists may also coincide.
They are fixed before sampling. There is no bound on unrestricted cliques here. -/
def BlocksGoal : Prop :=
  ∀ α b c d : ℝ, 2 < α → 0 < b → 0 ≤ c → 0 < d → b+c+d < 1 →
  ∀ᶠ a : ℕ in atTop, ∀ k : ℕ, Large α d k → (k:ℝ) ≤ (a:ℝ)^c →
    ∀ (V : Type) [Fintype V] [LinearOrder V], a ≤ Fintype.card V → Fintype.card V ≤ a^2 →
    ∀ A : Fin k → V → Prop, (∀ i, (univ.filter (A i)).card = a) →
    probability (V := V) (density α a k)
      (fun R => ¬ ListsHard A (level α d k) (price α b d a k) R) ≤ 2/(a:ℝ)

end Ramsey.Unary
