module
public import Ramsey.CliqueLift.Induction

/-! # Lifting a clique cap by a second partition cap -/

@[expose] public section
noncomputable section
open scoped Classical BigOperators
open Function Finset Filter
namespace Ramsey.CliqueLift

/-- The construction only uses the palette size constraint and the
three input witnesses. The coarse label at the last stage has H+1 values. -/
theorem finite_lift {k q p B N b H s : ℕ} {D : ℕ → ℕ} (size : H*b ≤ k)
    (old : Built k q p B N) (cover : Cover (H*B) s)
    (packs : ∀ t ∈ Icc 1 H, Pack k b s t (D t)) :
    Built k (q+p) q (H+1) (N * ∏ t ∈ Icc 1 H, D t) := by
  have h : H*b ≤ (univ : Finset (Fin k)).card := by simpa using size
  obtain ⟨U,_,hU⟩ := exists_subset_card_eq h
  obtain ⟨A⟩ := stages old cover packs H le_rfl U hU
  exact A.finish

theorem result : Ramsey.CliqueLift.LiftGoal := by
  intro k q p B N b H s D _ _ _ _ _ _ size old cover packs
  exact finite_lift size old cover packs

end Ramsey.CliqueLift
