module
public import Ramsey.Slice.Column

/-! # A low-rank column graph with many prescribed cliques -/

@[expose] public section
noncomputable section
open scoped Classical
open Function Finset Module
namespace Ramsey.Slice
open Parity (K)

abbrev Label (a : ℕ) := Fin (64*a) → Bool
abbrev Aux (a : ℕ) := Fin (512*a)
abbrev Bits (a : ℕ) := Bool × (Fin a ⊕ Aux a)

theorem vec_card (D : Type) [Fintype D] [DecidableEq D] : Fintype.card (Vec D) = 2^(2*Fintype.card D) := by
  simp [Vec,K,ZMod.card,two_mul,pow_add]

theorem sample_room (a : ℕ) (h : 1 ≤ a) :
    Fintype.card (Fin a × Label a) ^ Fintype.card (Fin (4096*a)) *
      (Fintype.card (Vec (Fin a ⊕ Aux a)) ^ Fintype.card (Fin a ⊕ Aux a) *
        (2^Fintype.card (Fin a ⊕ Aux a))^Fintype.card (Fin (4096*a))) <
      Fintype.card (Vec (Aux a)) ^ Fintype.card (Fin (4096*a)) := by
  rw [vec_card,vec_card,Fintype.card_prod]
  simp only [Label,Aux,Fintype.card_fun,Fintype.card_bool,Fintype.card_sum,Fintype.card_fin]
  refine lt_of_le_of_lt (Nat.mul_le_mul_right _
    (Nat.pow_le_pow_left (Nat.mul_le_mul_right _ (Nat.lt_two_pow_self (n:=a)).le) _)) ?_
  simp only [← pow_add,← pow_mul]
  exact Nat.pow_lt_pow_right (by decide) (by nlinarith [show 1 ≤ a^2 from Nat.one_le_pow _ _ h])

theorem exists_column_pure (a : ℕ) (ha : 1 ≤ a) :
    ∃ C : Column (Fin a) (Label a) (Bits a) (4096*a), PureLinks C.E C.p := by
  obtain ⟨q,hq⟩ := lift_rank (tail (J:=Fin a) (R:=Aux a)) (sample_room a ha)
  refine column_pure q ?_ hq
  simp only [Fintype.card_sum,Fintype.card_fin,Aux]
  omega

theorem exists_column (a : ℕ) (ha : 1 ≤ a) :
    Nonempty (Column (Fin a) (Label a) (Bits a) (4096*a)) := by
  obtain ⟨C,_⟩ := exists_column_pure a ha
  exact ⟨C⟩

end Ramsey.Slice
