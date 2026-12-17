module
public import Ramsey.Near.Tradeoff
public import Ramsey.Window.Dimension

/-! # A lower tail with a Mills ratio for the number of monomials -/

@[expose] public section
noncomputable section
open scoped Classical BigOperators
open Finset Real
namespace Ramsey.Near.Tradeoff

variable {m t : ℕ}

theorem central (m : ℕ) : √((m:ℝ)+1) * m.centralBinom ≤ (2:ℝ)^(2*m) := by
  induction m with
  | zero => norm_num [Nat.centralBinom]
  | succ m ih =>
    have hc : ((m:ℝ)+1) * (m+1).centralBinom = 2*(2*(m:ℝ)+1)*m.centralBinom := by
      exact_mod_cast Nat.succ_mul_centralBinom_succ m
    have hs : √((m:ℝ)+1+1) * (2*(2*m+1)) ≤ 4*√((m:ℝ)+1)*((m:ℝ)+1) := by
      apply le_of_sq_le_sq _ (by positivity)
      rw [mul_pow,sq_sqrt (by positivity),mul_pow (4*_),mul_pow (4:ℝ),sq_sqrt (by positivity)]
      linarith only [Nat.cast_nonneg (α:=ℝ) m]
    rw [show 2*(m+1) = 2*m+2 by omega,pow_add,Nat.cast_add,Nat.cast_one]
    apply le_of_mul_le_mul_right _ (show 0 < (m:ℝ)+1 by positivity)
    calc
      _ = √((m:ℝ)+1+1) * (2*(2*m+1)) * m.centralBinom := by
        linarith only [congrArg (√((m:ℝ)+1+1) * ·) hc]
      _ ≤ 4*√((m:ℝ)+1)*((m:ℝ)+1)*m.centralBinom := by gcongr
      _ = (√((m:ℝ)+1)*m.centralBinom)*2^2*((m:ℝ)+1) := by ring
      _ ≤ _ := by gcongr

theorem pade (x : ℝ) (hx : 0 ≤ x) : exp x * (2-x) ≤ 2+x := by
  let f (y : ℝ) := 2+y - exp y * (2-y)
  have hd (y : ℝ) : HasDerivAt f (1 - exp y*(1-y)) y := by
    convert ((hasDerivAt_id' y).const_add 2).sub
      ((hasDerivAt_exp y).mul ((hasDerivAt_id' y).const_sub 2)) using 1
    ring
  have h : Monotone f := by
    apply monotone_of_deriv_nonneg (fun y => (hd y).differentiableAt)
    intro y
    rw [(hd y).deriv]
    have hi := mul_le_mul_of_nonneg_left (add_one_le_exp (-y)) (exp_pos y).le
    rw [← exp_add,add_neg_cancel,exp_zero] at hi
    linarith
  have := h hx
  simpa [f] using this

theorem step (m k : ℕ) :
    exp ((2*(k:ℝ)+1)/((m:ℝ)+1/2)) * (m-k:ℝ) ≤ m+k+1 := by
  let b := (m:ℝ)+1/2
  let x := (2*(k:ℝ)+1)/b
  have hb : 0 < b := by unfold b; positivity
  have he : x*b = 2*(k:ℝ)+1 := div_mul_cancel₀ _ hb.ne'
  have h := mul_le_mul_of_nonneg_right (pade x (by unfold x; positivity)) hb.le
  change exp x * ((m:ℝ)-k) ≤ _
  unfold b at h he
  linarith only [h,he,congrArg (exp x * ·) he]

theorem layer (ht : t ≤ m) :
    exp ((t:ℝ)^2 / ((m:ℝ)+1/2)) * (2*m).choose (m-t) ≤ m.centralBinom := by
  induction t with
  | zero => simp [Nat.centralBinom]
  | succ k ih =>
    have h := Nat.choose_succ_right_eq (2*m) (m-(k+1))
    rw [show m-(k+1)+1 = m-k by omega,show 2*m-(m-(k+1)) = m+k+1 by omega] at h
    have hi : ((2*m).choose (m-k) : ℝ)*((m:ℝ)-k) =
        (2*m).choose (m-(k+1)) * ((m:ℝ)+k+1) := by
      rw [← Nat.cast_sub (by omega : k ≤ m)]
      exact_mod_cast h
    have hp : 0 < (m:ℝ)-k := sub_pos.mpr (by exact_mod_cast (show k < m by omega))
    apply le_of_mul_le_mul_right _ hp
    rw [Nat.cast_add,Nat.cast_one,show ((k:ℝ)+1)^2 = (k:ℝ)^2+(2*k+1) by ring,
      add_div,exp_add]
    let c := ((2*m).choose (m-(k+1)):ℝ)
    calc
      _ = exp ((k:ℝ)^2/(m+1/2:ℝ)) * c * (exp ((2*(k:ℝ)+1)/(m+1/2:ℝ)) * (m-k:ℝ)) := by
        unfold c; ring
      _ ≤ exp ((k:ℝ)^2/(m+1/2:ℝ)) * c * ((m:ℝ)+k+1) :=
        mul_le_mul_of_nonneg_left (step m k) (by unfold c; positivity)
      _ = (exp ((k:ℝ)^2/(m+1/2:ℝ)) * (2*m).choose (m-k)) * ((m:ℝ)-k) := by
        unfold c; rw [mul_assoc,← hi,mul_assoc]
      _ ≤ _ := mul_le_mul_of_nonneg_right (ih (by omega)) hp.le

theorem telescope (m k : ℕ) (hk : k ≤ m) :
    2*m*Window.size (2*m) k + k*(2*m).choose k ≤
    2*k*Window.size (2*m) k + 2*m*(2*m).choose k := by
  unfold Window.size
  induction k with
  | zero => simp
  | succ k ih =>
    have h := Nat.choose_succ_right_eq (2*m) k
    have he : (2*m).choose (k+1) * (k+1) + (2*m).choose k * k = (2*m).choose k * (2*m) := by
      rw [h,← Nat.mul_add,Nat.sub_add_cancel (by omega)]
    rw [sum_range_succ]
    linarith only [ih (by omega),he,Nat.zero_le (∑ i ∈ range (k+1), (2*m).choose i)]

end Ramsey.Near.Tradeoff
