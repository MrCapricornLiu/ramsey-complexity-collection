module
public import Ramsey.Capacity.Choice

/-! # Turning signed sums into balanced cuts preserving pairs -/

@[expose] public section
noncomputable section
open Finset MvPolynomial
open scoped Classical
namespace Ramsey.Capacity

namespace Moments
variable {α β γ : Type} {H q : ℕ}

theorem twice_card (T : Finset γ) (u : γ → α) (ω : α → Bool) (z : Bool) :
    2 * ((T.filter fun x => ω (u x) = z).card:ℤ) = T.card + sgn z * mass T u ω := by
  have eq (x : γ) : 2 * (if ω (u x) = z then (1:ℤ) else 0) = 1 + sgn z * sign (u x) ω := by
    cases h : ω (u x) <;> cases z <;> simp [sign,sgn,h]
  have h := sum_congr (s₁:=T) rfl (fun x _ => eq x)
  simpa only [← mul_sum,sum_add_distrib,sum_const,nsmul_eq_mul,mul_one,sum_boole,mass] using h

theorem four_card [DecidableEq α] (T : Finset γ) (u v : γ → α) (ω : α → Bool) (z : Bool) :
    T.card + sgn z * mass T u ω + sgn z * mass T v ω + corr T u v ω ≤
      4 * ((T.filter fun x => ω (u x) = z ∧ ω (v x) = z).card:ℤ) := by
  have pt (x : γ) : 1 + sgn z * sign (u x) ω + sgn z * sign (v x) ω + bond (u x) (v x) ω ≤
      4 * (if ω (u x) = z ∧ ω (v x) = z then (1:ℤ) else 0) := by
    by_cases he : u x = v x
    · cases h : ω (v x) <;> cases z <;> norm_num [sign,sgn,bond,he,h]
    cases h : ω (u x) <;> cases g : ω (v x) <;> cases z <;> norm_num [sign,sgn,bond,he,h,g]
  have h := sum_le_sum (s:=T) (fun x _ => pt x)
  simpa only [← mul_sum,sum_add_distrib,sum_const,nsmul_eq_mul,mul_one,sum_boole,mass,corr] using h

theorem error (x : ℤ) (r t : ℕ) (h : x^2 ≤ 5*(r:ℤ)*t)
    (u : ℕ) (hu : 45*r*t ≤ u^2) :
    -(u:ℤ) ≤ 3*x ∧ 3*x ≤ u := by
  have e : 45*(r:ℤ)*t ≤ (u:ℤ)^2 := by exact_mod_cast hu
  have b : (3*x)^2 ≤ (u:ℤ)^2 := by nlinarith
  have c := sq_le_sq.mp b
  rw [abs_of_nonneg (show 0 ≤ (u:ℤ) by positivity)] at c
  exact abs_le.mp c

theorem split [Fintype α] [DecidableEq α] (T : Finset γ) (J : Finset β) (t : γ → α)
    (u v : β → α) (hw : 0 < T.card) (hr : 0 < J.card) (ht : Thin T t H)
    (hu : Thin J u H) (hv : Thin J v H)
    (hb : 45*H ≤ T.card) (hq : 4*q ≤ J.card) (hs : 45*J.card*H ≤ (J.card-4*q)^2) :
    ∃ ω : α → Bool, ∀ z : Bool,
      3 * (T.filter fun x => ω (t x) = z).card ≤ 2*T.card ∧
      q ≤ (J.filter fun x => ω (u x) = z ∧ ω (v x) = z).card := by
  obtain ⟨ω,a,b,c,d⟩ := choose T J t u v hw hr ht hu hv
  have e := error _ _ _ a T.card (by
    rw [show 45*T.card*H = 45*H*T.card by ring,sq]
    exact Nat.mul_le_mul_right _ hb)
  have f := error _ _ _ b _ hs
  have g := error _ _ _ c _ hs
  have i := error _ _ _ d _ hs
  refine ⟨ω,fun z => ?_⟩
  have j := twice_card T t ω z
  have k := four_card J u v ω z
  cases z <;> simp [sgn] at j k <;> omega

end Moments

end Ramsey.Capacity
