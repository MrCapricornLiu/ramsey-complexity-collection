module
public import Ramsey.PruneRandom.Factor

/-! # Bounding the average optional weight with the matching endpoints fixed -/

@[expose] public section
noncomputable section
open scoped Classical BigOperators
open Function Finset Filter
namespace Ramsey.PruneRandom
open Signed Prune
open Guards (mark mark_of mark_not mark_nonneg mark_mono mark_union avg_product)

variable {r n t : ℕ} {P F M : Finset (Edge r)} {ω : Bits r n}

theorem outer_nonneg (ω : Bits r n) (F M : Finset (Edge r)) (X : Side r n)
    (i : Fin r) (x : Fin n) : 0 ≤ outer ω F M X i x := by
  unfold outer
  split
  · exact zero_le_one
  exact mass_nonneg _ _ _

/-- Expanding the product on one star uses at most 2^(4t) words.
Each nonconstant term costs at most 2^(-5t). -/
theorem outer_bound [NeZero n] (h : Legal t P F M) (hw : Regular ω t)
    (X : Side r n) (i : Fin r) :
    (𝔼 x, outer ω F M X i x) ≤ 1 + (1/2:ℝ)^t := by
  by_cases hi : i ∈ center M
  · simp [outer,hi]
  let A := incident F i
  let g (D : Finset (Edge r)) := 𝔼 x, word ω i D X x
  have h₀ : g ∅ = 1 := by simp [g,word]
  have he : (𝔼 x, outer ω F M X i x) = ∑ D ∈ A.powerset, g D := by
    simp only [outer,ite_eq_right hi,mass,prod_one_add,expect_sum_comm]
    rfl
  have hh : |(∑ D ∈ A.powerset, g D) - g ∅| ≤
      (A.powerset.card:ℝ) * (1/2:ℝ)^(5*t) := by
    apply sum_off _ _ (by simp) g (by positivity)
    intro D hd hn
    obtain ⟨e,he⟩ := nonempty_iff_ne_empty.mpr hn
    exact hw i D X ⟨e,he,(mem_filter.mp (mem_powerset.mp hd he)).2⟩
  have hu : (A.powerset.card:ℝ) * (1/2:ℝ)^(5*t) ≤ (1/2:ℝ)^t := by
    rw [card_powerset,Nat.cast_pow,Nat.cast_ofNat]
    calc
      _ ≤ 2^(4*t) * (1/2:ℝ)^(5*t) :=
        mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) (incident_size h i hi))
          (by positivity)
      _ = _ := by
        rw [show 5*t = 4*t+t by omega,pow_add,← mul_assoc,← mul_pow]
        norm_num
  rw [he]
  have := (abs_le.mp hh).2.trans hu
  linarith

theorem outer_product [NeZero n] (hr : r ≤ 2^t) (h : Legal t P F M)
    (hw : Regular ω t) (X : Side r n) :
    (∏ i, 𝔼 x, outer ω F M X i x) ≤ 3 := by
  calc
    _ ≤ ∏ _ : Fin r, Real.exp ((1/2:ℝ)^t) := by
      apply prod_le_prod₀ (fun i _ => expect_nonneg (fun _ _ => outer_nonneg _ _ _ _ _ _))
      intro i _
      exact (outer_bound h hw X i).trans (by rw [add_comm]; exact Real.add_one_le_exp _)
    _ = Real.exp ((r:ℝ)*(1/2:ℝ)^t) := by
      rw [prod_const,card_univ,Fintype.card_fin,Real.exp_nat_mul]
    _ ≤ Real.exp 1 := by
      rw [Real.exp_le_exp,one_div_pow,mul_one_div,div_le_iff₀ (by positivity),one_mul]
      exact_mod_cast hr
    _ ≤ 3 := Real.exp_one_lt_d9.le.trans (by norm_num)

theorem mass_bound [NeZero n] (hr : r ≤ 2^t) (ht : 8 ≤ t) (h : Legal t P F M)
    (hw : Regular ω t) (X : Side r n) :
    (𝔼 Y, mass ω F (patch (center M) X Y)) ≤ 2^(8*t*M.card) := by
  simp_rw [factor h]
  rw [← mul_expect,avg_product (outer ω F M X)]
  calc
    _ ≤ 2^(4*t*M.card) * (3:ℝ) := by
      exact mul_le_mul
        ((mass_le _ _ _).trans (pow_le_pow_right₀ (by norm_num) (inside_size h)))
        (outer_product hr h hw X)
        (prod_nonneg (fun _ _ => expect_nonneg fun _ _ => outer_nonneg _ _ _ _ _ _))
        (by positivity)
    _ ≤ 2^(4*t*M.card) * (2:ℝ)^2 :=
      mul_le_mul_of_nonneg_left (by norm_num) (by positivity)
    _ ≤ _ := by
      rw [← pow_add]
      apply pow_le_pow_right₀ (by norm_num)
      have := h.pos
      nlinarith

end Ramsey.PruneRandom
