module
public import Ramsey.ColourLoad.Upper

/-! # Completion after deleting few vertices, for every admissible plan -/

@[expose] public section
noncomputable section
open Finset Filter Function
open scoped Classical BigOperators
open Ramsey.Guards Ramsey.Triangular
namespace Ramsey.ColourLoad

section
variable {t r n : ℕ} {P : Plan t r n}

def deletionTerm (P : Plan t r n) (x : Data t r n) (y : Paint n) : ℝ :=
  (t:ℝ)^2/(n:ℝ) * (P.drop x y).card

def errorTerm (P : Plan t r n) (x : Data t r n) (y : Paint n) : ℝ :=
  (t:ℝ)^4 * exceptionCost P x y

def total (P : Plan t r n) (x : Data t r n) (y : Paint n) : ℝ :=
  deletionTerm P x y + errorTerm P x y + penalty P x y

theorem deletion_mean (a : Large t) (hn : t ≤ n) (ha : Admissible P) :
    (𝔼 x, 𝔼 y, deletionTerm P x y) ≤ 1/(t:ℝ) := by
  simp only [deletionTerm,← mul_expect]
  apply le_trans (mul_le_mul_of_nonneg_left ha.deletion (by positivity))
  have ht := a.t0
  have hn' := lt_of_lt_of_le ht hn
  exact le_of_eq (by field_simp)

theorem error_mean (a : Large t) (ha : Admissible P) :
    (𝔼 x, 𝔼 y, errorTerm P x y) ≤ 2/(t:ℝ)^2 := by
  simp only [errorTerm,← mul_expect]
  apply le_trans (mul_le_mul_of_nonneg_left (exception_mean ha) (by positivity))
  have ht := a.t0
  exact le_of_eq (by field_simp)

theorem total_mean (a : Large t) (ha : Admissible P) (hr : 1 ≤ r) (hn : t ≤ n)
    (hsize : (n:ℝ) ≤ two (2*r*t)) : (𝔼 x, 𝔼 y, total P x y) < 1 := by
  simp only [total,expect_add_distrib]
  exact lt_of_le_of_lt (add_le_add (add_le_add (deletion_mean a hn ha) (error_mean a ha))
    (penalty_mean a ha hr hsize)) a.total_small

end

section
variable {t r n : ℕ} {P : Plan t r n}

theorem finish_of_total (a : Large t) (ha : Admissible P) (hn : t ≤ n)
    {x : Data t r n} {y : Paint n} (h : total P x y < 1) : Finish t r n := by
  have hd : 0 ≤ deletionTerm P x y := by rw [deletionTerm]; positivity
  have he : 0 ≤ errorTerm P x y := mul_nonneg (by positivity) (exception_nn _ _ _)
  have hp := penalty_nn a P x y
  unfold total at h
  have ht := a.pos
  have hn' : (0:ℝ)<n := by exact_mod_cast lt_of_lt_of_le a.t0 hn
  apply finish_of a ha _ (loads_of_penalty a ha (by linarith))
  · have hh : errorTerm P x y ≤ 1 := by linarith
    rw [errorTerm,mul_comm] at hh
    exact (le_div_iff₀ (by positivity)).mpr hh
  · have hh : deletionTerm P x y ≤ 1 := by linarith
    rw [deletionTerm,div_mul_eq_mul_div,div_le_iff₀ hn',one_mul,mul_comm] at hh
    exact (le_div_iff₀ (by positivity)).mpr hh

theorem achieve (a : Large t) (hr : 1 ≤ r) (hn : t ≤ n) (hsize : (n:ℝ) ≤ two (2*r*t))
    (P : Plan t r n) (ha : Admissible P) : Finish t r n := by
  have := a.labels r
  by_contra ht
  have hh (x : Data t r n) (y : Paint n) : 1 ≤ total P x y :=
    le_of_not_gt fun h => ht (finish_of_total a ha hn h)
  apply (total_mean a ha hr hn hsize).not_ge
  exact le_expect univ_nonempty fun x _ => le_expect univ_nonempty fun y _ => hh x y

theorem result : LoadGoal := by
  filter_upwards [eventual_large] with t a
  exact fun _ _ hr hn hsize P ha => achieve a hr hn hsize P ha

end



end Ramsey.ColourLoad
