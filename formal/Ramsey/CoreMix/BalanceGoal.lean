module
public import Ramsey.CoreMix.FrameGoal
public import Ramsey.ReserveJanson.BucketGoal

/-! # Replacing selected forbidden cells by a balanced signed template -/

@[expose] public section
noncomputable section
open scoped Classical BigOperators
open Function Finset Filter
namespace Ramsey.CoreMix

open CoreCost CoreFlow UniformMatrix CoreLocal CorePartition
open ReserveJanson (Forbidden Opposite blocked bucketCost)

/-- Both scales are taken from the very same repair of the matrix. -/
structure CutRoom (b : Budget) (n : ℕ) (a : ℝ) : Prop where
  height : 2 * (n:ℝ)^a ≤ b.D
  deviation : (n:ℝ)^(-a/8) + 1/(n:ℝ)^a + 2*(n:ℝ)^a*b.all.atom ≤ b.η

def BalanceGoal : Prop :=
  ∀ {n k q : ℕ} {a : ℝ} {V : Type} {G : BitsGraph V} {c : Bool}
    {R : Forbidden k V} {e : Fin k → Fin q → V} {b : Budget},
    0 < q → 1/(q:ℝ) ≤ b.short.atom → b.Valid k → CutRoom b n a →
    Injective (uncurry e) → Weighted G c n a → Opposite (edge G) c R →
    ∃ A, Masked b R e A ∧ inputCost (fun _ _ => 1/(q:ℝ)) A ≤
      2 * bucketCost R e + (k:ℝ)^2 * b.init / 2

end Ramsey.CoreMix
