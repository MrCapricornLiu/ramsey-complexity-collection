module
public import Ramsey.CorePartition.Failure

/-! # A quantitative localization estimate independent of the ambient size -/

@[expose] public section
noncomputable section
open scoped Classical BigOperators
open Finset
namespace Ramsey.CorePartition

open CoreCost

theorem location_arithmetic {m a ε s : ℝ} (hm : 0 < m) (hε : 0 < ε) (hε' : ε ≤ 1)
    (ha : 0 ≤ a) (ha' : a ≤ ε^2/1024) (hs : 0 < s)
    (h : (1-a)*m*(s - 2*((1-a)*m))^2 ≤ 2*s*(2*(1+2*a)*m^2 - 2*((1-a)*m)^2)) :
    |s - 2*m| ≤ ε*m ∧ 2*(1+2*a)*m^2 - 2*((1-a)*m)^2 + a*m^2/2 ≤ ε*m^2 := by
  have hv : 1024*a ≤ ε := by nlinarith only [ha',mul_le_mul_of_nonneg_left hε' hε.le]
  have ha₀ : 1024*a ≤ 1 := hv.trans hε'
  have hm₀ : m/2 ≤ (1-a)*m := by
    linarith only [mul_le_mul_of_nonneg_right ha₀ hm.le,hm]
  have hm₁ : (1-a)*m ≤ m := by linarith only [mul_nonneg ha hm.le]
  have hg : 2*(1+2*a)*m^2 - 2*((1-a)*m)^2 ≤ 8*a*m^2 := by
    linarith only [sq_nonneg (a*m)]
  have hgap : (s - 2*((1-a)*m))^2 ≤ 32*a*m*s := by
    apply le_of_mul_le_mul_left _ hm
    linarith only [h,mul_le_mul_of_nonneg_left hg hs.le,
      mul_le_mul_of_nonneg_right hm₀ (sq_nonneg (s - 2*((1-a)*m)))]
  have hsmall : s ≤ 4*m := by
    by_contra! he
    have hl : s/2 ≤ s - 2*((1-a)*m) := by linarith only [he,hm₁]
    have hs' := pow_le_pow_left₀ (by positivity) hl 2
    linarith only [hgap,hs',mul_le_mul_of_nonneg_right ha₀ (mul_nonneg hm.le hs.le),
      mul_lt_mul_of_pos_right he hs,mul_pos hm hs]
  have hmain : |s - 2*((1-a)*m)| ≤ ε*m/2 := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [sq_abs]
    linarith only [hgap,mul_le_mul_of_nonneg_left hsmall (mul_nonneg ha hm.le),
      mul_le_mul_of_nonneg_right ha' (sq_nonneg m),sq_nonneg (ε*m)]
  constructor
  · obtain ⟨h₁,h₂⟩ := abs_le.mp hmain
    rw [abs_le]
    constructor <;> linarith only [h₁,h₂,mul_le_mul_of_nonneg_right hv hm.le,
      mul_nonneg ha hm.le,mul_pos hε hm]
  linarith only [hg,mul_le_mul_of_nonneg_right hv (sq_nonneg m),mul_nonneg ha (sq_nonneg m)]

theorem localization : LocalizationGoal := by
  intro I _ D W m ε a hd hw hm hε hε' ha ha' hcost hr hfail
  have hz : 0 ≤ (1-a)*m := by
    apply mul_nonneg _ hm.le
    nlinarith only [hε',ha',mul_le_mul_of_nonneg_left hε' hε.le]
  obtain ⟨U,hU,_,hu,hout⟩ := capacity_failure hd hw hcost hr hz hfail
  have hs : 0 < (U.card:ℝ) := by exact_mod_cast hU.card_pos
  obtain ⟨h₁,h₂⟩ := location_arithmetic hm hε hε' ha ha' hs hu
  exact ⟨U,h₁,hout.trans h₂⟩

end Ramsey.CorePartition
