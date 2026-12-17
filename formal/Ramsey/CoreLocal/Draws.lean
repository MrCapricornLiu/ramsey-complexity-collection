module
public import Ramsey.CoreLocal.Product
public import Ramsey.CorePartition.CollisionGoal

/-! # Local functions of four independently sampled coordinates -/

@[expose] public section
noncomputable section
open Finset
open scoped Classical BigOperators
namespace Ramsey.CoreLocal

open CoreCost CoreFlow UniformMatrix

open CorePartition
variable {I V : Type} [Fintype I] [Fintype V] {p : I → V → ℝ} {i j l r : I}

theorem ProductLaw.of_distinct4 (hp : ProductLaw p) (hd : Distinct4 i j l r)
    (f : V → V → V → V → ℝ) :
    independent p (fun z => f (z i) (z j) (z l) (z r)) =
      ∑ a, p i a * ∑ b, p j b * ∑ c, p l c * ∑ d, p r d * f a b c d := by
  obtain ⟨hij, hil, hir, hjl, hjr, hlr⟩ := hd
  rw [resample p i (hp.mass i)]
  simp only [Function.update_self, Function.update_of_ne hij.symm,
    Function.update_of_ne hil.symm, Function.update_of_ne hir.symm]
  refine sum_congr rfl fun a _ => congrArg (p i a * ·) ?_
  rw [resample p j (hp.mass j)]
  simp only [Function.update_self, Function.update_of_ne hjl.symm, Function.update_of_ne hjr.symm]
  refine sum_congr rfl fun b _ => congrArg (p j b * ·) ?_
  rw [resample p l (hp.mass l)]
  simp only [Function.update_self, Function.update_of_ne hlr.symm]
  refine sum_congr rfl fun c _ => congrArg (p l c * ·) ?_
  rw [resample p r (hp.mass r)]
  simp only [Function.update_self, hp.const]

end Ramsey.CoreLocal
