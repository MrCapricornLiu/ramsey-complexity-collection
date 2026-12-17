module
public import Ramsey.CoreFlow.Forecast

/-! # Mean absolute deviation of a prediction after observing one coordinate -/

@[expose] public section
noncomputable section
open scoped Classical BigOperators
open Function Finset Filter
namespace Ramsey.CoreFlow

open CoreCost UniformMatrix
open Real (exp)

variable {I V : Type}
  {W B : Table I V} {k A η D θ τ L M H : ℝ} {x z : I → V} {p b : I → V → ℝ}
  {w : (I → V) → ℝ} {S : Finset I} {π : I → ℕ} {i j l : I}

variable [Fintype V]

variable {U : Finset I}

theorem move_weighted
    (hW : Integral W B) (j : I) (v : V) (hc : Cut (W l i) k η D)
    (hp : Dist (p i) k) (hl : Dist (p l) k) :
    (∑ y, p i y *
      |(∑ u, raw W p i y l u * mark W B l j u v) -
       (∑ u, p l u * mark W B l j u v)|) ≤ 2 * (η+D*k) := by
  let g := fun u => mark W B l j u v / 2
  have hg (u : V) : |g u| ≤ 1 := by
    have h := (hW.bounds l j u v).2.2
    unfold g
    rw [abs_of_nonneg (by linarith)]
    linarith
  let d := deviation (W l i) (p l) g
  apply le_trans _ (mul_le_mul_of_nonneg_left ((hc _ hl g hg).2 _ hp) (by norm_num : (0:ℝ)≤2))
  rw [mul_sum]
  apply sum_le_sum
  intro y _
  have he :
      (∑ u, raw W p i y l u * mark W B l j u v) -
        (∑ u, p l u * mark W B l j u v) = 2 * d y := by
    unfold d deviation g raw
    rw [mul_sum,← sum_sub_distrib]
    exact sum_congr rfl (fun _ _ => by ring)
  rw [he,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)]
  unfold d
  exact le_of_eq (by ring)

theorem move_sum [Fintype I] (hW : Integral W B) (hc : CutAll W k η D)
    (hp : Dist (p i) k) (hs : ∀ l ∈ U, Dist (p l) k) (hi : i ∉ U)
    (he : 0 ≤ η + D*k) (j : I) (v : V) :
    (∑ y, p i y * |forecast W B (raw W p i y) U j v - forecast W B p U j v|)
      ≤ 2*Fintype.card I*(η+D*k) := by
  let f := fun y l => |(∑ u, raw W p i y l u * mark W B l j u v) -
         (∑ u, p l u * mark W B l j u v)|
  calc
    _ ≤ ∑ y, ∑ l ∈ U, p i y * f y l := by
      apply sum_le_sum
      intro y _
      rw [forecast,forecast,← sum_sub_distrib,← mul_sum]
      exact mul_le_mul_of_nonneg_left (abs_sum_le_sum_abs _ _) (hp.nonneg _)
    _ ≤ ∑ _l ∈ U, 2 * (η+D*k) := by
      rw [sum_comm]
      apply sum_le_sum
      intro l hl
      exact move_weighted hW j v (hc l i (by rintro rfl; contradiction)) hp (hs l hl)
    _ ≤ _ := by
      rw [sum_const,nsmul_eq_mul]
      have h0 : (U.card:ℝ) ≤ Fintype.card I := by exact_mod_cast card_le_univ U
      linarith only [mul_le_mul_of_nonneg_right h0 he]

theorem row_abs (hp : Dist (p i) k) (hj : Dist (p j) k)
    (hc : Cut (W i j) k η D) :
    (∑ v, p j v * |(∑ y, p i y * W i j y v) - 1|) ≤ η + D*k := by
  have h := (hc _ hp (fun _ => 1) (fun _ => by norm_num)).2 _ hj
  simpa only [deviation,mul_one,mul_sub,sum_sub_distrib,hp.mass] using h

end Ramsey.CoreFlow
