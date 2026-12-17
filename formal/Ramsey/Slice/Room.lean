module
public import Ramsey.Slice.Pad
public import Ramsey.Slice.Size

/-! # Budget for the design and the isolated component -/

@[expose] public section
noncomputable section
open scoped Classical
open Function BinaryRamsey Finset
namespace Ramsey.Slice

variable {m a : ℕ}

abbrev Rows (m a : ℕ) := Active a ⊕ Fin (3*m-(a+1+32768*a))

theorem design (m : ℕ) (ha : 1 ≤ a) :
    Nonempty (Design (Rows m a) (Fin a) (Label a) (Active a) (Bits a) (4096*a)) := by
  obtain ⟨c,hc⟩ := labels ha
  obtain ⟨H⟩ := exists_column a ha
  exact ⟨Embedding.inl,fun x => Sum.elim (c x) (fun _ => false),hc,H⟩

theorem rows (hm : 2^24 ≤ m) : Fintype.card (Rows m (scale m)) + scale m + 1 = 3*m := by
  obtain ⟨_,h,_⟩ := scale_bounds hm
  simp only [Rows,Active,Fintype.card_sum,Fintype.card_fin]
  omega

theorem block_room (hm : 2^24 ≤ m) :
    Fintype.card (Block (Rows m (scale m)) (Fin (scale m))
      (Label (scale m)) (Active (scale m))) ≤ 2^m := by
  obtain ⟨ha,hl,hu⟩ := scale_bounds hm
  have hs := rows hm
  let a := scale m
  have h : a ≤ 2^a := Nat.lt_two_pow_self.le
  have h₁ : Fintype.card (Rows m a) * 2 ≤ 2^(65*a) := by
    calc
      _ ≤ 2^21 * 2^a := by unfold a at *; omega
      _ ≤ _ := by rw [← pow_add]; exact Nat.pow_le_pow_right (by decide) (by unfold a; omega)
  have h₂ : a * 2^(64*a) ≤ 2^(65*a) := by
    refine le_trans (Nat.mul_le_mul_right _ h) ?_
    rw [← pow_add,show a+64*a=65*a by omega]
  have h₃ : 32768*a * (a*2) ≤ 2^(65*a) := by
    calc
      _ = 2^16 * (a*a) := by ring
      _ ≤ 2^16 * (2^a * 2^a) := Nat.mul_le_mul_left _ (Nat.mul_le_mul h h)
      _ ≤ _ := by
        rw [← pow_add,← pow_add]
        exact Nat.pow_le_pow_right (by decide) (by unfold a; omega)
  have h₄ : 4 * 2^(65*a) ≤ 2^m := by
    rw [show 4=2^2 by decide,← pow_add]
    exact Nat.pow_le_pow_right (by decide) (by unfold a; omega)
  simp only [Block,Witness,Fintype.card_sum,Fintype.card_prod,Label,Active,
    Fintype.card_fun,Fintype.card_bool,Fintype.card_fin]
  simp only [Rows,Active,Fintype.card_sum,Fintype.card_fin] at h₁
  unfold a at *
  omega

end Ramsey.Slice
