module
public import Ramsey.Triangular.Limit
public import Ramsey.Triangular.Goal

/-! # Absorbing the floor and vertex loss into the absolute constant -/

@[expose] public section
noncomputable section
open scoped Classical BigOperators
open Function Finset Filter
namespace Ramsey.Triangular

theorem absorb {t : ℝ} (ht : 8 ≤ t) :
    1+1/t^2 ≤ (1-1/t^2)*two (1/t) := by
  have hp : 0 < t := by linarith
  have h₁ : 1+1/(2*t) ≤ two (1/t) := by
    rw [two,Real.rpow_def_of_pos (by norm_num)]
    have he := Real.add_one_le_exp (Real.log 2 * (1/t))
    refine le_trans ?_ he
    field_simp
    linarith [Real.log_two_gt_d9]
  have h₂ : 0 ≤ 1-1/t^2 := by
    rw [sub_nonneg,div_le_iff₀ (by positivity),one_mul]
    nlinarith
  apply le_trans _ (mul_le_mul_of_nonneg_left h₁ h₂)
  field_simp
  nlinarith

namespace Scale
variable {t r n : ℕ} {A D : ℝ} (s : Scale t r n D A)
include s

theorem floor_absorb :
    target t r A ≤ ((n:ℝ)*(1-1/(t:ℝ)^2))*two (1/(t:ℝ)) := by
  have hh : (t:ℝ)^2 ≤ n := by
    have hu := power_bits t 2
    apply hu.trans
    apply le_trans _ s.lower
    apply tm
    push_cast
    linarith [s.bits_lt,s.left,s.arg_t]
  have h₁ : target t r A ≤ n*(1+1/(t:ℝ)^2) := by
    rw [mul_add,mul_one,←mul_div_assoc,mul_one]
    exact s.full.le.trans (by gcongr; exact (le_div_iff₀ (pow_pos s.hp 2)).mpr (by simpa))
  rw [mul_assoc]
  exact h₁.trans (mul_le_mul_of_nonneg_left (absorb (by linarith [s.tr])) s.npos.le)

theorem final_scale {l : ℕ} (hl : r+2 = l) :
    bound t l (65*A) ≤ (n:ℝ)*(1-1/(t:ℝ)^2) := by
  have ht : 2 ≤ t := by have := s.tt; omega
  have he : 16*loss t r A + 1 ≤ 65*A*((r:ℝ)+1)*(Real.logb 2 t)^2 := by
    have ha : 0 ≤ A := by linarith [s.ample]
    have hv := pow_le_pow_left₀ (bits_nonneg t) (bits_hi ht) 2
    have hm := mul_le_mul_of_nonneg_left hv (show 0 ≤ A*r by positivity)
    have hb : 1 ≤ A*(Real.logb 2 t)^2 := by nlinarith [log_lo ht,s.ample]
    have hp : 0 ≤ A*r*(Real.logb 2 t)^2 := by positivity
    unfold loss
    linarith only [hm,hp,hb]
  apply (mul_le_mul_iff_left₀ (tp (1/(t:ℝ)))).mp
  apply le_trans _ s.floor_absorb
  rw [bound,target,mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  change two _ * _ ≤ _
  rw [← ta,←hl,arg,alpha]
  push_cast
  apply tm
  field_simp [s.hp]
  linarith only [he]

end Scale

end Ramsey.Triangular
