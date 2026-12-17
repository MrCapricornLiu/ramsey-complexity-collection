module
public import Ramsey.CellCover.Union

/-! # All membership patterns of a short segment -/

@[expose] public section
noncomputable section
open scoped Classical BigOperators
open Function Finset Filter
namespace Ramsey.CellCover
open CellDag

variable {I : Type} [Fintype I] {w p : ℕ}

theorem enough_batches (hw : 10000*(300*w) ≤ 2^w)
    (hp : p = 1 ∨ p = 2) (hI : Fintype.card I ≤ 300*w) :
    10000*Fintype.card I ≤ 2^(w*p) := by
  have hpos : 0 < p := by omega
  exact ((Nat.mul_le_mul_left _ hI).trans hw).trans
    (Nat.pow_le_pow_right (by decide) (Nat.le_mul_of_pos_right _ hpos))

theorem rectangle (S : I → Finset (Fin 10000)) (hS : ∀ i, CellDag.rate p ≤ (S i).card) :
    CellDag.rate p ^ Fintype.card I ≤ (Fintype.piFinset S).card := by
  rw [Fintype.card_piFinset]
  have h : ∏ _ : I, CellDag.rate p ≤ ∏ i, (S i).card := prod_le_prod (fun i _ => hS i)
  simpa only [prod_const,card_univ] using h

theorem pattern_miss (hw : 10000*(300*w) ≤ 2^w) (hp : p = 1 ∨ p = 2)
    (hI : Fintype.card I ≤ 300*w) (S : I → Finset (Fin 10000))
    (hS : ∀ i, CellDag.rate p ≤ (S i).card) :
    Fintype.card (I → Finset (Fin 10000)) *
      (Fintype.card (I → Fin 10000) - (Fintype.piFinset S).card)^(choices w p) <
      Fintype.card (I → Fin 10000) ^ choices w p := by
  have hc : Fintype.card (I → Finset (Fin 10000)) = 2^(10000*Fintype.card I) := by
    rw [Fintype.card_fun,Fintype.card_finset,Fintype.card_fin,pow_mul]
  have hb : Fintype.card (I → Fin 10000) ≤ 2^(97*w*p)*(Fintype.piFinset S).card := by
    rw [Fintype.card_fun,Fintype.card_fin]
    exact (batch hp hI).trans (Nat.mul_le_mul_left _ (rectangle S hS))
  rw [hc,choices_eq]
  exact miss Fintype.card_pos (card_le_univ _) hb (enough_batches hw hp hI) (Nat.two_pow_pos _)

end Ramsey.CellCover
