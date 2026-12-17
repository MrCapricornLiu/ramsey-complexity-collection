module
public import Ramsey.CoreRates.Failures

/-! # Total failure probability and the short coefficient -/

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

theorem gap_pow {n : ℕ → ℕ}
    (he : Tendsto (fun m => (n m:ℝ) * b.eta m) atTop (𝓝 0)) :
    Tendsto (fun m => (1+b.eta m)^(n m)) atTop (𝓝 1) := by
  have hx := he.rexp
  rw [Real.exp_zero] at hx
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hx
  · exact fun m => one_le_pow₀ (le_add_of_nonneg_right (Good.etanon b m))
  intro m
  dsimp only
  rw [Real.exp_nat_mul]
  apply pow_le_pow_left₀ (add_nonneg zero_le_one (Good.etanon b m))
  linarith only [Real.add_one_le_exp (b.eta m)]

theorem eta_linear (h : Good b) :
    Tendsto (fun m => (1+b.eta m)^(3*m)) atTop (𝓝 1) := by
  apply gap_pow
  simpa only [Nat.cast_mul,Nat.cast_ofNat,pow_one,eta,rate] using
    polynomial_decay 3 1 (show -(b.a/16) < 0 by linarith only [h.small.1])

theorem eta_square (h : Good b) :
    Tendsto (fun m => (1+b.eta m)^((3*m)^2)) atTop (𝓝 1) := by
  apply gap_pow
  have ht := polynomial_decay 9 2 (show -(b.a/16) < 0 by linarith only [h.small.1])
  refine ht.congr' (Eventually.of_forall fun m => ?_)
  unfold eta rate
  push_cast
  ring

theorem coefficient (b : Rates) :
    Tendsto (fun m => (b.budget m).coeff (3*m)) atTop (𝓝 2) := by
  have ht := CoreDrawScale.factor_sq.div_const (1/2)
  norm_num at ht
  simpa only [Budget.coeff,budget,div_div_eq_mul_div,div_one] using ht

theorem short_price (h : Good b) :
    ∀ᶠ m : ℕ in atTop, (b.budget m).coeff (3*m) *
        ((b.short m).limit (3*m) (b.eta m))^(3*m) ≤ 3 := by
  have ht := (coefficient b).mul (eta_square h)
  rw [mul_one] at ht
  filter_upwards [ht.eventually_le_const (by norm_num : (2:ℝ)<3)] with m hm
  simpa only [Test.limit,short,one_mul,pow_zero,mul_one,sq,pow_mul] using hm

theorem lost (h : Good b) : Tendsto (fun m => (b.budget m).waste (3*m)) atTop (𝓝 0) :=
  h.decay _ (init_small h)

theorem mixed_loss (h : Good b) :
    Tendsto (fun m => loss (3*m) (factor (tol m)) ((b.budget m).waste (3*m))
      (b.ξ^4+8*b.χ) (b.budget m).init) atTop (𝓝 (b.ξ^4+8*b.χ)) := by
  have hn : Tendsto (fun m : ℕ => 3*m) atTop atTop := by
    apply tendsto_atTop_mono (f:=id) _ tendsto_id
    intro m
    dsimp
    omega
  have h₁ : Tendsto (fun m : ℕ => 12/((3*m:ℕ):ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop ((tendsto_natCast_atTop_atTop (R:=ℝ)).comp hn)
  have h₂ : Tendsto (fun m => 65536*((3*m:ℕ):ℝ)*(b.budget m).init) atTop (𝓝 0) := by
    have ht := (use_init h 1).const_mul (65536*3)
    rw [mul_zero] at ht
    exact ht.congr' (Eventually.of_forall fun m => by push_cast; ring)
  have hg := CoreDrawScale.growth_limit
  have ht := (((hg.sub_const 1).add (lost h)).add
    (hg.mul (((h₂.const_add (b.ξ^4+8*b.χ))).add h₁)))
  simpa only [loss,sub_self,add_zero,one_mul,zero_add] using ht

theorem safe_risk (h : Good b) :
    ∀ᶠ m : ℕ in atTop, (b.budget m).risk (3*m) ≤ 1/2 := by
  have ht := (((lost h).add (short_failure h)).add (all_failure h)).add
    ((mixed_loss h).div_const (16*b.a^4))
  have ha := h.small.1
  have hx : 0+0+0+(b.ξ^4+8*b.χ)/(16*b.a^4) < 1/2 := by
    rw [zero_add,zero_add,zero_add,div_lt_iff₀ (by positivity)]
    linarith only [h.cycles.2.2,show 0 < b.a^4 by positivity]
  exact ht.eventually_le_const hx

end Ramsey.CoreRates
