module
public import Ramsey.Unary.SharpGoal
public import Ramsey.Palette.Classification

/-! # Specialization of the earlier exact board classification -/
@[expose] public section
noncomputable section
open Finset
open scoped Classical
namespace Ramsey.Unary

lemma complete_board (ι V : Type) [Fintype V] :
    grid (fun v u : V => v ≠ u) (fun (_ : ι) _ => True) =
    Palette.board id (univ : Finset V) := by
  have he : (grid (fun v u : V => v ≠ u) (fun (_ : ι) _ => True)).K =
      (Palette.board (ι := ι) id (univ : Finset V)).K := by
    funext S x
    apply propext
    constructor
    · intro h
      exact ⟨fun _ _ => mem_univ _,fun _ hi _ hj he => by_contra fun hn => h.2 _ hi _ hj hn he⟩
    · intro h
      exact ⟨fun _ _ => trivial,fun _ hi _ hj hn he => hn (h.2 hi hj he)⟩
  exact (by cases heq : grid (fun v u : V => v ≠ u) (fun (_ : ι) _ => True)
            cases heq' : Palette.board (ι := ι) id (univ : Finset V)
            rw [heq,heq'] at he
            congr)

theorem sharp : SharpGoal := by
  intro ι V F _ _ _ _ _ q hq hk hv
  dsimp only
  rw [complete_board]
  have hr : Palette.Rich (id : V → V) (base V F) := by
    intro v f hf hz
    exact funext fun u => (hf u v).trans (hz v rfl)
  have hu : (1 : V → F) ∈ base V F := fun _ _ => rfl
  have hc : (univ : Finset V).card = 2*q := card_univ.trans hv
  refine ⟨?_,?_,?_⟩
  · intro _ W hw
    obtain ⟨v,_,hn⟩ := exists_mem_notMem_of_card_lt_card
      (show W.card < (univ : Finset V).card by omega)
    exact ⟨v,trivial,fun u h he => hn (he.symm ▸ h)⟩
  · rw [hr.live_descent hu hk (show q < (univ : Finset V).card by omega)]
    omega
  · intro S i hs hi
    rw [hr.live hu hi (Subset.refl _) (show S.card ≤ (univ : Finset V).card by omega)]
    have := card_erase_of_mem hi
    omega

end Ramsey.Unary
