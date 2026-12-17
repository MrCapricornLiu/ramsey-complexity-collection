module
public import Ramsey.Triangular.Fibre

/-! # Expected loss in the one-layer construction -/

@[expose] public section
noncomputable section
open scoped Classical BigOperators
open Function Finset Filter
namespace Ramsey.Triangular

open Guards
variable {t n : ℕ}

theorem remove_charge (x : Single n t) (y : Paint n) :
    ((remove x y).card:ℝ) ≤ ∑ T ∈ univ.powersetCard (limit t),
      (limit t:ℝ)*mark (inClass x y T) := by
  let v := (univ : Site n).powersetCard (limit t)
  have hh := card_biUnion_le (t := id) (s := v.filter (inClass x y))
  change (remove x y).card ≤ _ at hh
  apply le_trans (Nat.cast_le.mpr hh)
  rw [Nat.cast_sum,sum_filter]
  apply sum_le_sum
  intro T hT
  have hc := (mem_powersetCard.mp hT).2
  by_cases h : inClass x y T <;> simp [h,hc]

theorem remove_avg (ht : 2 ≤ t) :
    (𝔼 x : Single n t, 𝔼 y, ((remove x y).card : ℝ)) ≤
      (n:ℝ)^(limit t) * ((limit t:ℝ) * ((4*(2:ℝ)^(t-1)) *
      ((share t)^(limit t) * two (-edges (limit t))))) := by
  apply le_trans (expect_le_expect (fun x _ => expect_le_expect (fun y _ => remove_charge x y)))
  simp_rw [expect_sum_comm,←mul_expect]
  let a := (limit t:ℝ) * ((4*(2:ℝ)^(t-1)) *
      ((share t)^(limit t) * two (-edges (limit t))))
  apply le_trans (b := ∑ _ ∈ (univ : Site n).powersetCard (limit t), a)
  · apply sum_le_sum
    intro T hT
    have hv := inClass_probability ht T
    rw [(mem_powersetCard.mp hT).2] at hv
    exact mul_le_mul_of_nonneg_left hv (Nat.cast_nonneg _)
  rw [sum_const,nsmul_eq_mul,card_powersetCard,card_univ,Fintype.card_fin]
  have hq := tp (-edges (limit t))
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.choose_le_pow n (limit t))
    (show 0 ≤ a by unfold a share; positivity)

namespace Scale
variable {A D : ℝ} (s : Scale t 1 n D A)
include s

theorem share_bound : (n:ℝ)*share t ≤ two (2*bits t) := by
  have ht : 1 ≤ t := by have := s.tt; omega
  have h₁ : (n:ℝ) ≤ (t:ℝ)*two (t+1) := by
    apply le_trans s.approx
    apply mul_le_mul (div_le_self s.hp.le (by linarith [Real.add_one_le_exp 1]))
      (tm _) (tp _).le s.hp.le
    have h := s.arg_hi
    norm_num [alpha] at h
    linarith
  have h₂ : two ((t:ℝ)+1) = (2:ℝ)^(t-1)*4 := by
    rw [←tn,Nat.cast_sub ht,Nat.cast_one,
      show (4:ℝ) = two 2 by norm_num [two,Real.rpow_ofNat],←ta]
    congr 1
    ring
  have hv : (t:ℝ)*16 ≤ two (2*bits t) := by
    have h₂ := power_bits t 2
    norm_num at h₂
    exact le_trans (by nlinarith [s.tr]) h₂
  rw [h₂] at h₁
  apply le_trans _ hv
  rw [share,←mul_div_assoc,div_le_iff₀ (by positivity)]
  linarith only [h₁]

theorem cells_le : (2:ℝ)^(t-1) ≤ n := by
  apply le_trans _ s.lower
  rw [←tn]
  exact tm ((Nat.cast_le.mpr (Nat.sub_le _ _)).trans s.arg_t)

theorem lim_bounds :
    0 < limit t ∧ (limit t:ℝ) ≤ two (bits t) := by
  have ht : (0:ℝ) < limit t := by linarith [limit_real t,s.left]
  refine ⟨by exact_mod_cast ht,le_trans ?_ (two_bits t)⟩
  linarith [limit_real t,s.left,s.bits_lt]

theorem deletion :
    (𝔼 x : Single n t, 𝔼 y, ((remove x y).card : ℝ)) ≤ (n:ℝ)/(t:ℝ)^3 := by
  apply le_trans (remove_avg (by have := s.tt; omega))
  rw [le_div_iff₀ (pow_pos s.hp _)]
  have hn : 0 < share t := by unfold share; positivity
  let L := limit t
  have hh : (n:ℝ)^L * ((L:ℝ) * ((4*(2:ℝ)^(t-1)) *
        ((share t)^L * two (-edges L)))) * (t:ℝ)^3 =
      (2:ℝ)^(t-1) * (4*(L:ℝ)*((n:ℝ)*share t)^L * two (-edges L) * (t:ℝ)^3) := by
    rw [mul_pow]; ring
  rw [hh]
  have hq := tp (-edges L)
  apply le_trans (mul_le_mul_of_nonneg_right s.cells_le (by positivity))
  apply mul_le_of_le_one_right s.npos.le
  have h₁ := s.lim_bounds.2
  have h₂ := pow_le_pow_left₀ (mul_nonneg s.npos.le hn.le) s.share_bound L
  have h₃ := power_bits t 3
  apply le_trans (mul_le_mul (mul_le_mul_of_nonneg_right (mul_le_mul
      (mul_le_mul_of_nonneg_left h₁ (by norm_num : (0:ℝ) ≤ 4)) h₂
      (by positivity) (mul_nonneg (by norm_num) (tp _).le)) hq.le)
      h₃ (by positivity)
      (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) (tp _).le)
        (pow_nonneg (tp _).le _)) hq.le))
  rw [show (4:ℝ) = two 2 by norm_num [two,Real.rpow_ofNat], tpow,←ta,←ta,←ta,←ta]
  apply le_trans _ tz.le
  apply tm
  rw [epoly,show (L:ℝ) = 16*bits t from limit_real t]
  push_cast
  nlinarith [s.left]

end Scale

end Ramsey.Triangular
