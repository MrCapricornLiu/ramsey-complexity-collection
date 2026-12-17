module
public import Ramsey.CellCover.Patterns

/-! # Short-segment rectangle covers at both rates -/

@[expose] public section
noncomputable section
open scoped Classical BigOperators
open Function Finset Filter
namespace Ramsey.CellCover
open CellDag

/-- Every width with enough independent batches is admissible. -/
theorem for_width (w : ℕ) (hw : 10000*(300*w) ≤ 2^w) : Covers w := by
  intro p hp I _ hI
  obtain ⟨A,hA⟩ := hit_all (choices w p)
    (fun S : I → Finset (Fin 10000) => ∀ i, CellDag.rate p ≤ (S i).card)
    (fun S => Fintype.piFinset S) (pattern_miss hw hp hI)
  refine ⟨A,?_⟩
  intro S hS
  obtain ⟨j,hj⟩ := hA S hS
  exact ⟨j,Fintype.mem_piFinset.mp hj⟩

theorem large (w : ℕ) (hw : 32 ≤ w) : Covers w := by
  apply for_width
  induction w, hw using Nat.le_induction with
  | base => norm_num
  | succ w hw ih =>
    rw [pow_succ]
    omega

theorem covers32 : Covers 32 := large _ le_rfl

theorem result : Ramsey.CellDag.CoverGoal :=
  ⟨32,by decide,covers32⟩

end Ramsey.CellCover
