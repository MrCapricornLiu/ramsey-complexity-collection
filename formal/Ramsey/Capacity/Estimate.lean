module
public import Ramsey.Capacity.Optimize

/-! # Uniform numerical bound for board refutations -/

@[expose] public section
noncomputable section
open Finset MvPolynomial
open scoped Classical
namespace Ramsey.Capacity

open Plan
variable {m d R s W : ℕ} {F : Type} [Field F]

def bound (m d s : ℕ) := 2^21 * (m + min (2^d) (s^2 / 2^d) * (d+1))

theorem bound_base : 2^21*m ≤ bound m d s :=
  Nat.mul_le_mul_left _ (Nat.le_add_right _ _)

theorem coarse_bound (hm : 8*2^d ≤ m) (h : d < 2^18 ∨ 2^d ≤ s) :
    3*m + 2*2^d*price d ≤ bound m d s := by
  rcases h with h|h
  · have hp : price d ≤ 3*2^18 := by unfold price; omega
    have ht := Nat.mul_le_mul_left (2*2^d) hp
    exact le_trans (by omega) bound_base
  have hq : 2^d ≤ s^2 / 2^d := by
    apply (Nat.le_div_iff_mul_le (by positivity)).mpr
    rw [← sq]
    exact Nat.pow_le_pow_left h 2
  have hp : 2*2^d*price d ≤ 6*(2^d*(d+1)) := by
    apply le_trans (Nat.mul_le_mul_left _ (show price d ≤ 3*(d+1) by unfold price; omega))
    exact le_of_eq (by ring)
  unfold bound
  rw [min_eq_left hq]
  omega

theorem slot_bound (hm : 8*2^d ≤ m) (hw : W ≤ 49*2^d) :
    3*m+price d+2*W ≤ bound m d s := by
  have := Nat.lt_two_pow_self (n:=d)
  apply le_trans _ bound_base
  unfold price
  omega

theorem total_bound (hm : 8*2^d ≤ m) (hs : s ≤ 2^d)
    (h : leaf d R*(d+1) ≤ 2^20*2^d + 4*(s^2/2^d+1)*(d+1)) :
    total m d R ≤ bound m d s := by
  have hq : s^2 / 2^d ≤ 2^d := Nat.div_le_of_le_mul (by
    rw [← sq]
    exact Nat.pow_le_pow_left hs 2)
  have hp : 3*leaf d R*price d ≤ 9*(leaf d R*(d+1)) := by
    unfold price
    nlinarith
  have hc : 4*(s^2/2^d+1)*(d+1) = 4*((s^2/2^d)*(d+1)) + 4*(d+1) := by ring
  rw [hc] at h
  have hprice : price d ≤ 3*2^d := by
    have := Nat.lt_two_pow_self (n:=d)
    unfold price
    omega
  have := Nat.lt_two_pow_self (n:=d)
  unfold total start work bound
  rw [min_eq_right hq]
  omega

theorem Board.refute (B : Board m d F) (hm : 8*2^d ≤ m) (hm' : m < 16*2^d)
    (hs : B.allSlots.card + 1 ≤ 3*m+s) :
    PC B.prem (bound m d s) 1 := by
  have hc := Nat.one_le_two_pow (n:=d)
  by_cases h : d < 2^18 ∨ 2^d ≤ s
  · exact relax (B.coarse.run (by omega)) (coarse_bound hm h)
  push Not at h
  have hw : B.allSlots.card ≤ 49*2^d := by omega
  by_cases ha : B.allSlots.card < 3*m
  · have t := B.slots B.allSlots
    rw [B.full] at t
    exact relax (t.run ha) (slot_bound hm hw)
  obtain ⟨R,hr,hss,hp⟩ := depth_choice h.1 h.2.le
  have t := B.middle hr (by omega) hw
  exact relax (t.run (by omega)) (total_bound hm h.2.le hp)

end Ramsey.Capacity
