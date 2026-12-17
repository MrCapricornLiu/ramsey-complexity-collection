module
public import Ramsey.Near.Gaussian
public import Ramsey.Near.Result

/-! # Cost of repairing an arbitrary core at degree m+t -/

@[expose] public section
noncomputable section
open scoped Classical BigOperators
open Finset Real
namespace Ramsey.Near.Tradeoff

variable {m t : ℕ}

theorem loss (hp : 1 ≤ t) (ht : t ≤ m) :
    exp (-(t:ℝ)^2 / ((m:ℝ)+1/2)) ≤ 2 * exp (-(t:ℝ)^2 / m) := by
  have h : 0 < (m:ℝ) := by exact_mod_cast (show 0 < m by omega)
  have ht' : (t:ℝ) ≤ m := by exact_mod_cast ht
  rw [← div_le_iff₀ (exp_pos _),← exp_sub,← Real.le_log_iff_exp_le (by norm_num)]
  apply le_trans _ (show (1:ℝ)/2 ≤ log 2 by linarith [Real.log_two_gt_d9])
  field_simp
  nlinarith

theorem tail (hp : 1 ≤ t) (ht : t ≤ m) :
    (Window.size (2*m) (m-t):ℝ) ≤ 2*((2:ℝ)^m)^2*eta m t := by
  let V := Window.size (2*m) (m-t)
  let C := (2*m).choose (m-t)
  have hw : t * V ≤ m * C := by
    have h := telescope m (m-t) (Nat.sub_le _ _)
    have he : m-t+t = m := Nat.sub_add_cancel ht
    unfold V C
    linarith only [h, congrArg (· * Window.size (2*m) (m-t)) he, Nat.zero_le ((m-t)*C)]
  have hs : √(m:ℝ)*m.centralBinom ≤ (2:ℝ)^(2*m) :=
    (mul_le_mul_of_nonneg_right (sqrt_le_sqrt (le_add_of_nonneg_right zero_le_one))
      (Nat.cast_nonneg _)).trans (central m)
  have hc : (C:ℝ) ≤ exp (-(t:ℝ)^2 / ((m:ℝ)+1/2)) * m.centralBinom := by
    rw [neg_div,exp_neg,le_inv_mul_iff₀ (exp_pos _)]
    exact layer ht
  have ht' : 0 < (t:ℝ) := by exact_mod_cast hp
  apply le_of_mul_le_mul_left _ ht'
  calc
    _ ≤ (m:ℝ)*C := by exact_mod_cast hw
    _ ≤ (m:ℝ)*(2 * exp (-(t:ℝ)^2 / m) * m.centralBinom) :=
      mul_le_mul_of_nonneg_left (hc.trans (mul_le_mul_of_nonneg_right
        (loss hp ht) (Nat.cast_nonneg _))) (Nat.cast_nonneg _)
    _ = 2 * √(m:ℝ) * (√(m:ℝ)*m.centralBinom) * exp (-(t:ℝ)^2 / m) := by
      conv_lhs => lhs; rw [← sq_sqrt (Nat.cast_nonneg m)]
      ring
    _ ≤ 2 * √(m:ℝ) * 2^(2*m) * exp (-(t:ℝ)^2 / m) := by gcongr
    _ = _ := by
      unfold eta
      rw [mul_comm 2 m, pow_mul]
      field_simp

theorem checks_le (m r : ℕ) : checks m r ≤ 2 * Window.size (2*m) r := by
  open Parity Module Local in
    have hr : finrank K (V (Pair m) r) ≤ (Window.ball m r).card := by
      have h : V (Pair m) r = Submodule.span K ↑((Window.ball m r).image (bitMon K)) := by
        unfold V rm
        congr 1
        ext g
        simp [Window.ball,eq_comm]
      rw [h]
      exact (finrank_span_finset_le_card (R:=K) _).trans card_image_le
    rw [Window.ball_size] at hr
    unfold checks Check
    rw [Subspace.dual_finrank_eq,finrank_prod,two_mul]
    exact Nat.add_le_add ((Submodule.finrank_mono (V_mono (Pair m) (Nat.sub_le r 1))).trans hr) hr

open BinaryRamsey Local

theorem repair {u h : ℕ} {g : RG m} (hu : u ∈ Core.coreSizes (Core.signed g))
    (hs : NoLocal g (m-h)) (hp : 1 ≤ t) (hl : h ≤ t) (ht : t < m) :
    ∃ v, u ≤ v ∧ (v:ℝ) ≤ u + 4 * ((3*m).choose 2 : ℝ) * ((2:ℝ)^m)^2 * eta m t ∧
      Costs g (m+t) v := by
  have hr : Rich g (m-t) := fun f hf => rich hs f (Parity.V_mono _ (by omega) hf)
  obtain ⟨v,hv,hv',hd⟩ := deterministic (d:=m+t) hu hr (by omega) (by omega) (by omega)
  have hpair : Fintype.card (Pairs m) = (3*m).choose 2 := by
    unfold Pairs
    rw [Fintype.card_subtype,Fintype.card_product_filter_lt]
    simp [Position]
  refine ⟨v,hv,?_,hd⟩
  rw [hpair] at hv'
  calc
    _ ≤ (u:ℝ) + (3*m).choose 2 * (2 * (Window.size (2*m) (m-t):ℝ)) := by
      exact_mod_cast hv'.trans (Nat.add_le_add_left (Nat.mul_le_mul_left _ (checks_le m _)) _)
    _ ≤ (u:ℝ) + (3*m).choose 2 * (2 * (2*((2:ℝ)^m)^2*eta m t)) := by
      gcongr; exact tail hp ht.le
    _ = _ := by ring

end Ramsey.Near.Tradeoff
