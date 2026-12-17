module
public import Ramsey.CoreTailScale.Goal

/-! # Deterministic large-projection exponent and product estimate -/

@[expose] public section
noncomputable section
open Finset
open scoped Classical BigOperators
namespace Ramsey.CoreTailScale

open CoreMix ReserveJanson Filter Topology

variable {a d τ ν δ : ℝ} {m t : ℕ}

private theorem exponents (hd : 0 < d) (hτ : 0 < τ) (ha : 0 < a) (hs : a ≤ d*τ/200)
    (hν : ν ≤ a) (hδ : δ ≤ a) (ht : cutoff m τ < t) (ht' : t ≤ 3*m) :
    a*m*((3*m:ℕ):ℝ) + (a*(m:ℝ)^2 + (-1+2*a)*m*t +
      ((1-d)*m*t + 2*((ν+δ)*((3*m:ℕ):ℝ)^2)) + 5*a*m*((3*m:ℕ):ℝ)) ≤
      -(d*τ/2)*(m:ℝ)^2 := by
  have h₁ : τ*m < (t:ℝ) := (Nat.floor_lt (mul_nonneg hτ.le (Nat.cast_nonneg _))).mp ht
  have h₂ : (t:ℝ) ≤ 3*m := by exact_mod_cast ht'
  have h₃ := mul_le_mul_of_nonneg_left h₁.le (show 0 ≤ d*m by positivity)
  have h₄ := mul_le_mul_of_nonneg_left h₂ (show 0 ≤ a*m by positivity)
  have h₅ : 61*a ≤ d*τ/2 := by linarith only [ha,hs]
  push_cast
  linarith only [h₃,h₄,mul_le_mul_of_nonneg_right h₅ (sq_nonneg (m:ℝ)),
    mul_le_mul_of_nonneg_right hν (sq_nonneg (m:ℝ)),
    mul_le_mul_of_nonneg_right hδ (sq_nonneg (m:ℝ))]

theorem tail_bound (hd : 0 < d) (hτ : 0 < τ) (ha : 0 < a) (hs : a ≤ d*τ/200)
    (hν : ν ≤ a) (hδ : δ ≤ a) (ht : cutoff m τ < t) (ht' : t ≤ 3*m)
    {b : Budget} (hb : 0 < b.τ) (he : 0 ≤ b.η)
    (hcost : b.coeff (3*m) ≤ 3) (hH : b.H = (2:ℝ)^((-1+2*a)*(m:ℝ)))
    (hz : b.z = (1-d)*(m:ℝ)) (hν' : b.ν = ν) (hδ' : b.δ = δ)
    (hh : 0 ≤ b.all.height) (hl : b.all.limit (3*m) b.η ≤ (2:ℝ)^(5*a*(m:ℝ)))
    (ho : ((3*m:ℕ):ℝ)+1 ≤ (2:ℝ)^(a*(m:ℝ))) (hc : 3 ≤ (2:ℝ)^(a*(m:ℝ)^2)) :
    b.tailCost (3*m) t ≤ largeError m (d*τ/2) := by
  have h₁ : 0 ≤ b.coeff (3*m) := by unfold Budget.coeff CoreFlow.factor; positivity
  have h₂ : 0 ≤ b.all.limit (3*m) b.η := by unfold Test.limit; positivity
  have h₃ := hcost.trans hc
  unfold Budget.tailCost Budget.error largeError
  rw [hH,hz,hν',hδ']
  calc
    _ ≤ ((2:ℝ)^(a*m))^(3*m) *
        ((2:ℝ)^(a*(m:ℝ)^2) * ((2:ℝ)^((-1+2*a)*m))^t *
          (2:ℝ)^((1-d)*m*t+2*((ν+δ)*((3*m:ℕ):ℝ)^2)) * ((2:ℝ)^(5*a*m))^(3*m)) := by
      gcongr
    _ ≤ _ := by
      simp only [← Real.rpow_mul_natCast (by norm_num : (0:ℝ) ≤ 2),
        ← Real.rpow_add (by norm_num : (0:ℝ) < 2)]
      exact Real.rpow_le_rpow_of_exponent_le (by norm_num)
        (exponents hd hτ ha hs hν hδ ht ht')

end Ramsey.CoreTailScale
