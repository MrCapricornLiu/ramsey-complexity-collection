module
public import Ramsey.CoreCost.TangentGoal

/-! # The deficit in the capacity bound controls the exceptional set size -/

@[expose] public section
noncomputable section
open scoped Classical BigOperators
open Function Finset Filter
namespace Ramsey.CoreCost

variable {I : Type} {D : I → I → ℝ} {S T : Finset I} {z : ℝ}

theorem tangent (d s z : ℝ) (hd : 0 ≤ d) :
    (s + 2*z)^2 * defer d ≤ s^2 * d + 4*z^2 := by
  rw [defer,← mul_div_assoc,div_le_iff₀ (by positivity)]
  nlinarith [sq_nonneg (s*d-2*z)]

theorem balance : TangentGoal := by
  intro d hd hd'
  have hp : 0 < 1+d := by positivity
  unfold defer
  refine ⟨by positivity,?_,?_,fun s z => tangent d s z hd⟩
  · rw [div_le_div_iff₀ hp (by norm_num : (0:ℝ)<2)]
    linarith
  field_simp
  ring

theorem mass_charge (D : I → I → ℝ) (S : Finset I) :
    mass (charge D) S = 2 * mass (plan D) S := by
  simp only [mass,plan,charge,← mul_sum]
  ring

theorem support_line (h : ∀ i j, 0 ≤ D i j) (S : Finset I) (s z : ℝ) :
    (s + 2*z)^2 * mass (charge D) S ≤ 2*s^2*mass D S + 4*z^2*(S.card:ℝ)^2 := by
  have hh : (∑ i ∈ S, ∑ j ∈ S, (s + 2*z)^2 * defer (D i j)) ≤
      ∑ i ∈ S, ∑ j ∈ S, (s^2 * D i j + 4*z^2) :=
    sum_le_sum fun i _ => sum_le_sum fun j _ => tangent _ s z (h i j)
  simp only [sum_add_distrib,← mul_sum,sum_const,nsmul_eq_mul] at hh
  simp only [mass,charge,← mul_sum]
  linarith

theorem margin (h : ∀ i j, 0 ≤ D i j) (hs : S.Nonempty)
    {z : ℝ} (d : z * S.card ≤ mass (charge D) S) :
    z * ((S.card:ℝ) - 2*z)^2 ≤ 2*S.card*(mass D S - 2*z^2) := by
  have hp : 0 < (S.card:ℝ) := by exact_mod_cast hs.card_pos
  have hx := (mul_le_mul_of_nonneg_left d (sq_nonneg ((S.card:ℝ)+2*z))).trans
    (support_line h S (S.card:ℝ) z)
  apply le_of_mul_le_mul_left _ hp
  linarith only [hx]

theorem stability : StabilityGoal := by
  intro I D h S hs z hz d
  have a := margin h hs d
  refine ⟨?_,a⟩
  have hp : 0 < (S.card:ℝ) := by exact_mod_cast hs.card_pos
  exact sub_nonneg.mp (nonneg_of_mul_nonneg_right (le_trans (by positivity) a)
    (by positivity : 0 < 2*(S.card:ℝ)))

end Ramsey.CoreCost
