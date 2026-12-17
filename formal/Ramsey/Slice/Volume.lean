module
public import Ramsey.Slice.Words

/-! # Two elementary bounds for partial binomial sums -/

@[expose] public section
noncomputable section
open scoped Classical
open Finset
namespace Ramsey.Slice

variable (A : Type) [Fintype A]

theorem weight (t : ℕ) {q : ℚ} (hq : 0 ≤ q) (hq' : q ≤ 1) :
    q ^ t * ((sets A t).card : ℚ) ≤ (1 + q) ^ Fintype.card A := by
  calc
    _ = ∑ _s ∈ sets A t, q ^ t := by simp [mul_comm]
    _ ≤ ∑ s ∈ sets A t, q ^ s.card := by
      exact sum_le_sum fun _ hs => pow_le_pow_of_le_one hq hq' (mem_filter.mp hs).2
    _ ≤ ∑ s ∈ (univ : Finset A).powerset, q ^ s.card :=
      sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => pow_nonneg hq _)
    _ = (1 + q) ^ Fintype.card A := by
      simpa using (prod_one_add (f:=fun _ : A => q) univ).symm

theorem sets_small {a : ℕ} (ha : Fintype.card A ≤ 1026*a) :
    (sets A a).card ≤ 2^(40*a) := by
  have h : (1+(1/64:ℚ))^64 ≤ 4 := by norm_num
  have h' := weight A a (by norm_num : 0 ≤ (1/64:ℚ)) (by norm_num)
  have H : ((sets A a).card : ℚ) ≤ 2^(40*a) := by
    rw [div_pow,one_pow,one_div,inv_mul_le_iff₀ (by positivity)] at h'
    apply h'.trans
    calc
      _ ≤ 64^a * (1+1/64:ℚ)^(64*(17*a)) := by
        gcongr
        · norm_num
        · omega
      _ ≤ 64^a * 4^(17*a) := by rw [pow_mul]; gcongr
      _ = _ := by rw [pow_mul 4,← mul_pow,pow_mul 2]; norm_num
  exact_mod_cast H

theorem sets_crude (r : ℕ) : (sets A r).card ≤ (Fintype.card A + 1)^r := by
  induction r with
  | zero =>
    have he : sets A 0 = {∅} := by ext; simp [sets]
    simp [he]
  | succ r ih =>
    let f (z : Option A × Finset A) := z.1.elim z.2 fun i => insert i z.2
    have hs : sets A (r+1) ⊆ (univ ×ˢ sets A r).image f := by
      intro s h
      have hl := (mem_filter.mp h).2
      rcases s.eq_empty_or_nonempty with rfl|⟨i,hi⟩
      · exact mem_image.mpr ⟨(none,∅),by simp [sets],rfl⟩
      refine mem_image.mpr ⟨(some i,s.erase i),?_,insert_erase hi⟩
      simp [sets,card_erase_of_mem hi]
      omega
    apply (card_le_card hs).trans
    apply card_image_le.trans
    rw [card_product,card_univ,Fintype.card_option,pow_succ']
    exact Nat.mul_le_mul_left _ ih

end Ramsey.Slice
