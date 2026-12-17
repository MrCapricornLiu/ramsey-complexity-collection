module
public import Ramsey.CoreCountScale.Goal

/-! # The subset generating function with a fixed dyadic argument -/

@[expose] public section
noncomputable section
open scoped Classical BigOperators
open Finset Filter
namespace Ramsey.CoreCountScale

open CoreMix ReserveJanson

theorem generating (I : Type) [Fintype I] (s : ℕ) {x : ℝ} (hx : 0 ≤ x) (hx' : x ≤ 1) :
    (Count I s : ℝ) * x^s ≤ (1+x)^Fintype.card I := by
  have h := prod_one_add (s:=univ) (f:=fun _ : I => x)
  simp only [prod_const,card_univ,powerset_univ] at h
  rw [h,Count,← nsmul_eq_mul,← sum_const]
  exact le_trans
    (sum_le_sum (fun S hS => pow_le_pow_of_le_one hx hx' (mem_filter.mp hS).2))
    (sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => by positivity))

theorem dyadic {σ : ℝ} (hσ : 0 < σ) :
    ∃ r : ℝ, 0 < r ∧ 1 + (2:ℝ)^(-r) ≤ (2:ℝ)^(σ/24) := by
  have hb : 0 < (2:ℝ)^(σ/24) - 1 :=
    sub_pos.mpr (Real.one_lt_rpow (by norm_num) (by positivity))
  obtain ⟨n,hn⟩ := exists_pow_lt_of_lt_one hb (by norm_num : (2:ℝ)⁻¹ < 1)
  refine ⟨↑(n+1 : ℕ),by positivity,?_⟩
  have h := (pow_le_pow_of_le_one (by norm_num : (0:ℝ) ≤ 2⁻¹)
    (by norm_num) (Nat.le_succ n)).trans hn.le
  rw [Real.rpow_neg (by norm_num),Real.rpow_natCast,← inv_pow]
  exact le_sub_iff_add_le'.mp h

theorem all_sizes {σ r τ : ℝ} (hr : 0 < r) (ht : 0 < τ) (hτ : τ * r ≤ σ/8)
    (hx : 1 + (2:ℝ)^(-r) ≤ (2:ℝ)^(σ/24)) (m : ℕ) :
    (Count (Fin (3*m)) (cutoff m τ) : ℝ) ≤ (2:ℝ)^((σ/4)*m) := by
  have h₁ : (2:ℝ)^(-r) ≤ 1 := by
    simpa only [Real.rpow_zero] using Real.rpow_le_rpow_of_exponent_le
      (by norm_num : (1:ℝ) ≤ 2) (neg_nonpos.mpr hr.le)
  have h₂ := generating (Fin (3*m)) (cutoff m τ) (by positivity) h₁
  rw [Fintype.card_fin] at h₂
  apply le_of_mul_le_mul_right _ (by positivity : 0 < ((2:ℝ)^(-r))^(cutoff m τ))
  refine h₂.trans ((pow_le_pow_left₀ (by positivity) hx (3*m)).trans ?_)
  rw [← Real.rpow_mul_natCast (by norm_num),← Real.rpow_mul_natCast (by norm_num),
    ← Real.rpow_add (by norm_num)]
  apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
  have hfloor : (cutoff m τ:ℝ) ≤ τ*m := Nat.floor_le (by positivity)
  rw [Nat.cast_mul,Nat.cast_ofNat]
  linarith only [mul_le_mul_of_nonneg_right hfloor hr.le,
    mul_le_mul_of_nonneg_right hτ (Nat.cast_nonneg (α:=ℝ) m)]

theorem count : CountGoal := by
  intro σ hσ _
  obtain ⟨r,hr,hx⟩ := dyadic hσ
  let τ := min σ (σ/8/r)
  have ht : 0 < τ := by unfold τ; positivity
  have hτ : τ * r ≤ σ/8 := (le_div_iff₀ hr).mp (min_le_right _ _)
  exact ⟨τ,ht,min_le_left _ _,Eventually.of_forall (all_sizes hr ht hτ hx)⟩

end Ramsey.CoreCountScale
