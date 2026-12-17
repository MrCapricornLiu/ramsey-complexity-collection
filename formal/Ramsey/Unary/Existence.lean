module
public import Ramsey.Unary.Targets

/-! # Nonvacuity of the size bounds -/
@[expose] public section
noncomputable section
namespace Ramsey.Unary

/-- The final multiplication operand count is compared with actual finite
refutations. Each of the displayed totals includes all inputs used. -/
def UpperGoal : Prop :=
  ∀ (V : Type) [Fintype V] [Nonempty V] [LinearOrder V] (F : Type) [Field F]
    (R : V → V → Prop) (ordered : Bool) (k : ℕ), ¬ hasClique R k →
    ∃ n : ℕ, ∃ f : Sequence (Fin k) F R ordered n,
      f.degree ≤ k ∧ f.size ≤ (Fintype.card V + k + 4) * (Fintype.card V + 1)^(k+1) ∧
      ∀ q, (f.charged q).card ≤ (Fintype.card V).choose q

end Ramsey.Unary
