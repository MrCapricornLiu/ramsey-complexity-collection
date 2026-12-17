module
public import Ramsey.CliqueLift.TwoBlocks

/-! # Assembling the packed families one stage at a time -/

@[expose] public section
noncomputable section
open scoped Classical BigOperators
open Function Finset Filter
namespace Ramsey.CliqueLift

variable {k q p B b j n N D M s H : ℕ}

/-- Complementing both packed sets in U reverses the direction
of their difference. -/
theorem difference {U P Q : Finset (Fin k)} (h : Q ⊆ U) :
    Q \ P ⊆ (U \ P) \ (U \ Q) := by
  intro x hx
  obtain ⟨hq,hp⟩ := mem_sdiff.mp hx
  exact mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨h hq,hp⟩,fun hu => (mem_sdiff.mp hu).2 hq⟩

theorem step (cover : Cover M s) (fit : (j+1)*B ≤ M)
    (pack : Pack k b s (j+1) D)
    (prev : ∀ W : Finset (Fin k), W.card = j*b → Nonempty (Stage k q p B j W (Fin n)))
    (U : Finset (Fin k)) (hU : U.card = (j+1)*b) :
    Nonempty (Stage k q p B (j+1) U (Fin (n*D))) := by
  obtain ⟨P,hP,hsep⟩ := pack U hU
  have hc (i : Fin D) : (U \ P i).card = j*b := by
    rw [card_sdiff_of_subset (hP i).1,hU,(hP i).2,Nat.succ_mul,Nat.add_sub_cancel]
  let A : Blocks k q p B j D U (Fin n) :=
    ⟨fun i => U \ P i,fun _ => sdiff_subset,fun i => Classical.choice (prev _ (hc i))⟩
  have hs (i l : Fin D) (hne : i ≠ l) : s ≤ (A.active i \ A.active l).card :=
    (hsep l i hne.symm).trans (card_le_card (difference (hP l).1))
  obtain ⟨G⟩ := wiring A hs cover fit
  rw [Nat.mul_comm n D]
  exact ⟨G.stage.pull finProdFinEquiv.symm.toEmbedding⟩

theorem stages {D : ℕ → ℕ} (old : Built k q p B N) (cover : Cover (H*B) s)
    (packs : ∀ t ∈ Icc 1 H, Pack k b s t (D t)) (j : ℕ) (hj : j ≤ H)
    (U : Finset (Fin k)) (hU : U.card = j*b) :
    Nonempty (Stage k q p B j U (Fin (N * ∏ t ∈ Icc 1 j, D t))) := by
  induction j generalizing U with
  | zero =>
    rw [Icc_eq_empty (by decide : ¬(1:ℕ) ≤ 0),prod_empty,mul_one]
    exact start old U
  | succ j ih =>
    rw [prod_Icc_succ_top (show 1 ≤ j+1 by omega),← mul_assoc]
    exact step cover (Nat.mul_le_mul_right B hj) (packs _ (mem_Icc.mpr ⟨by omega,hj⟩))
      (ih (by omega)) U hU

end Ramsey.CliqueLift
