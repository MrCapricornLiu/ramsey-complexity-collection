module
public import Ramsey.CorePartition.Calculus

/-! # Mean absolute fluctuation of independent bounded-range summands -/

@[expose] public section
noncomputable section
open scoped Classical BigOperators
open Finset
namespace Ramsey.CorePartition

open CoreCost CoreLocal

variable {I V : Type} [Fintype I] [Fintype V] {p f : I → V → ℝ} {R : ℝ}

def centeredAt (p f : I → V → ℝ) (i : I) (u : V) : ℝ :=
  f i u - ∑ v, p i v * f i v

omit [Fintype I] in
theorem centeredAt_zero (hp : ProductLaw p) (f : I → V → ℝ) (i : I) :
    ∑ u, p i u * centeredAt p f i u = 0 := by
  simp only [centeredAt,mul_sub,sum_sub_distrib]
  rw [← sum_mul,hp.mass,one_mul,sub_self]

omit [Fintype I] in
theorem centeredAt_bound (hp : ProductLaw p) (hf : ∀ i u v, |f i u - f i v| ≤ R)
    (i : I) (u : V) : |centeredAt p f i u| ≤ R := by
  have he : centeredAt p f i u = ∑ v, p i v * (f i u - f i v) := by
    simp only [centeredAt,mul_sub,sum_sub_distrib]
    rw [← sum_mul,hp.mass,one_mul]
  rw [he]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ v, p i v * R := by
      refine sum_le_sum fun v _ => ?_
      rw [abs_mul,abs_of_nonneg (hp.nonneg i v)]
      exact mul_le_mul_of_nonneg_left (hf i u v) (hp.nonneg i v)
    _ = R := by rw [← sum_mul,hp.mass,one_mul]

theorem centeredAt_cross (hp : ProductLaw p) (hf : ∀ i u v, |f i u - f i v| ≤ R)
    (i j : I) :
    independent p (fun z => centeredAt p f i (z i) * centeredAt p f j (z j)) ≤
      if i = j then R^2 else 0 := by
  by_cases hij : i = j
  · subst j
    rw [ite_eq_left rfl]
    refine hp.mean fun z => ?_
    rw [← sq]
    exact (sq_le_sq.mpr ((centeredAt_bound hp hf i (z i)).trans (le_abs_self _)))
  rw [ite_eq_right hij,two_coordinates hp hij
    (fun u v => centeredAt p f i u * centeredAt p f j v)]
  have he (u : V) : (∑ v, p j v * (centeredAt p f i u * centeredAt p f j v)) = 0 := by
    simp_rw [mul_left_comm (p j _) (centeredAt p f i u)]
    rw [← mul_sum,centeredAt_zero hp,mul_zero]
  simp only [he,mul_zero,sum_const_zero,le_refl]

theorem centeredAt_square (hp : ProductLaw p) (hf : ∀ i u v, |f i u - f i v| ≤ R) :
    independent p (fun z => (∑ i, centeredAt p f i (z i))^2) ≤
      Fintype.card I * R^2 := by
  simp only [sq,sum_mul_sum,independent_fin]
  refine (sum_le_sum fun i _ => sum_le_sum fun j _ => centeredAt_cross hp hf i j).trans_eq ?_
  simp only [Fintype.sum_ite_eq,sum_const,card_univ,nsmul_eq_mul,sq]

theorem independent_sq (hp : ProductLaw p) (g : (I → V) → ℝ) :
    (independent p (fun z => |g z|))^2 ≤ independent p (fun z => (g z)^2) := by
  let a := independent p (fun z => |g z|)
  have hg (z : I → V) : 0 ≤ (g z)^2 - 2*a*|g z| + a^2 := by
    linarith only [sq_nonneg (|g z| - a),sq_abs (g z)]
  have h := hp.nonnegative hg
  rw [independent_add, independent_sub, independent_mul,hp.const] at h
  change 0 ≤ independent p (fun z => g z ^ 2) - 2*a*a + a^2 at h
  change a^2 ≤ _
  linarith only [h]

theorem fluctuation (hp : ProductLaw p) (hR : 0 ≤ R) (hf : ∀ i u v, |f i u - f i v| ≤ R) :
    independent p (fun z => |(∑ i, f i (z i)) - (∑ i, ∑ u, p i u * f i u)|) ≤
      Real.sqrt (Fintype.card I) * R := by
  have h := (independent_sq hp (fun z => ∑ i, centeredAt p f i (z i))).trans
    (centeredAt_square hp hf)
  simp only [centeredAt,sum_sub_distrib] at h
  exact le_of_sq_le_sq (by rw [mul_pow,Real.sq_sqrt (Nat.cast_nonneg _)]; exact h)
    (by positivity)

end Ramsey.CorePartition
