module
public import Ramsey.CoreRates.Rates
public import Ramsey.CoreDrawScale.Tolerance

/-! # Fitting both sets of posterior tests under one repair -/

@[expose] public section
noncomputable section
open scoped Classical BigOperators
open Function Finset Filter
namespace Ramsey.CoreRates

open CoreMix CoreFlow CoreLocal
open CoreDrawScale (tol)
open ReserveJanson (polynomial_decay bucketSize cutoff fullSize largeError localFloor)
open scoped Topology

open Rates
variable {b : Rates} {m : ℕ} {u v c : ℝ}

theorem short_valid (h : Good b) :
    ∀ᶠ m : ℕ in atTop, (b.short m).Valid (b.budget m).H := by
  have he : (-1+2*b.a)+(1-3*b.σ) < -2*b.σ := by linarith only [h.gap.2,h.small.1]
  filter_upwards [absorb he 2] with m hm
  refine ⟨(rate_pos _ _).le,le_rfl,?_⟩
  change 2 * rate (-1+2*b.a) m * rate (1-3*b.σ) m ≤ 1 * rate (-2*b.σ) m
  rw [one_mul,mul_assoc,rate_mul]
  exact hm

theorem long_valid (h : Good b) (m : ℕ) :
    (b.all m).Valid (b.budget m).H := by
  have he := rate_ge (show 0 ≤ 4*b.a by linarith only [h.small.1]) m
  refine ⟨(rate_pos _ _).le,one_le_mul_of_one_le_of_one_le (by norm_num : (1:ℝ) ≤ 2) he,?_⟩
  change 2 * rate (-1+2*b.a) m * (2:ℝ)^(m:ℝ) ≤
    2 * rate (4*b.a) m * rate (-2*b.a) m
  rw [show (2:ℝ)^(m:ℝ) = rate 1 m by rw [rate,one_mul],
    mul_assoc,mul_assoc (2:ℝ) (rate (4*b.a) m),rate_mul,rate_mul]
  rw [show -1 + 2*b.a+1 = 4*b.a+ -2*b.a by ring]

theorem start_atoms (h : Good b) :
    ∀ᶠ m : ℕ in atTop,
      (b.budget m).H * factor (tol m)^(3*m) * (2:ℝ)^(b.budget m).L ≤
        (b.short m).atom := by
  have he : (-1+2*b.a)+(1-4*b.σ) < -2*b.σ := by linarith only [h.gap.2,h.small.1]
  filter_upwards [absorb he 2, CoreDrawScale.factor_limit.eventually_le_const
    (by norm_num : (1:ℝ)<2)] with m hm ht
  change rate (-1+2*b.a) m * factor (tol m)^(3*m) * rate (1-4*b.σ) m ≤ rate (-2*b.σ) m
  apply le_trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ht
    (rate_pos _ _).le) (rate_pos _ _).le)
  rw [mul_comm _ (2:ℝ),mul_assoc,rate_mul]
  exact hm

theorem repair_room (h : Good b) :
    ∀ᶠ m : ℕ in atTop, CutRoom (b.budget m) (2^m) b.a := by
  have h₁ : -b.a/8 < -(b.a/16) := by linarith only [h.small.1]
  have h₂ : -b.a < -(b.a/16) := by linarith only [h.small.1]
  filter_upwards [absorb h₁ 2,absorb h₂ 6] with m h₃ h₄
  constructor
  · rw [rate_const]; exact le_rfl
  rw [rate_const,rate_const,one_div,
    show (rate b.a m)⁻¹ = rate (-b.a) m by simp [rate,Real.rpow_neg (by norm_num : (0:ℝ) ≤ 2)]]
  change _ + _ + 2*rate b.a m * rate (-2*b.a) m ≤ rate (-(b.a/16)) m
  rw [mul_assoc,rate_mul,show b.a + -2*b.a = -b.a by ring]
  linarith only [h₃,h₄]

theorem init_small (h : Good b) :
    ∀ᶠ m : ℕ in atTop, 0 ≤ (b.budget m).init ∧ (b.budget m).init ≤ rate (-(b.a/32)) m := by
  have h₁ : -(b.a/16) < -(b.a/32) := by linarith only [h.small.1]
  have h₂ : b.a + -2*b.σ < -(b.a/32) := by linarith only [h.gap.2,h.small.1]
  filter_upwards [absorb h₁ 2,absorb h₂ 4] with m h₃ h₄
  change 0 ≤ rate (-(b.a/16)) m + 2*rate b.a m * rate (-2*b.σ) m ∧ _ ≤ _
  unfold Budget.init
  simp only [Rates.budget,Rates.eta,Rates.short,mul_assoc,rate_mul]
  exact ⟨add_nonneg (rate_pos _ _).le (mul_nonneg (by norm_num) (rate_pos _ _).le),
    by linarith only [h₃,h₄]⟩

end Ramsey.CoreRates
