module
public import Ramsey.CellSelect.Scan

/-! # Selecting centres and joining the two selector slices -/

@[expose] public section
noncomputable section
open scoped Classical BigOperators
open Function Finset Filter
namespace Ramsey.CellSelect
open BinaryRamsey CellTree CellDag

theorem result : SelectionGoal := by
  intro m w hm hv g n L R J hr hj he hg hsolve
  have h : Setup L R J w := ⟨degree_pos hm,hv,hr,hj,he,hg,hsolve⟩
  have H (c : Bool) :
      Solve L {x : Assignment m | x none = c} (scanCost m w (roots m)) := by
    rw [← hr]
    exact h.scan c R (Subset.refl _) (Closed.bit h.pos none c)
      (fun _ hx => hx) (fun _ _ _ hi hn => (hn hi).elim)
  apply Solve.more _ (finish_cost m w)
  apply Solve.join (Closed.top m) (H false) (H true)
  intro x _
  change x none = false ∨ x none = true
  cases x none <;> simp

end Ramsey.CellSelect
