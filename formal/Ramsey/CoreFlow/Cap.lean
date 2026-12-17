module
public import Ramsey.CoreFlow.Support
public import Ramsey.CoreCost.Fibres

/-! # Capping a product before normalizing the next marginal -/

@[expose] public section
noncomputable section
open scoped Classical BigOperators
open Function Finset Filter
namespace Ramsey.CoreFlow

open CoreCost UniformMatrix

variable {I V : Type} [Fintype I] [Fintype V]
  {W B : Table I V} {k A η D : ℝ} {x z : I → V} {p : I → V → ℝ}
  {w : (I → V) → ℝ} {S : Finset I}

variable {m R t : ℝ} {q : I → V → ℝ} {i j : I} {U : Finset I}

def norm (q : I → V → ℝ) (W : Table I V) (m : ℝ)
    (x : I → V) (U : Finset I) (j : I) := ∑ v, capped q W m x U j v

omit [Fintype I] [Fintype V] in
theorem cap_le (h : ∀ j v, 0 ≤ q j v) (m : ℝ) (W : Table I V)
    (U : Finset I) (j : I) (x : I → V) (v : V) :
    capped q W m x U j v ≤ q j v * (2:ℝ)^m :=
  mul_le_mul_of_nonneg_left (min_le_left _ _) (h _ _)

omit [Fintype I] [Fintype V] in
theorem cap_more (h : ∀ j v, 0 ≤ q j v) (hW : Matrix W)
    (hm : ∀ i j u v, W i j u v = 0 ∨ 1 ≤ W i j u v)
    (hi : i ∉ U) (x : I → V) (y : V) (j : I) (m : ℝ) (v : V) :
    capped q W m (Function.update x i y) (insert i U) j v ≤
      capped q W m x U j v * W j i v y := by
  have he : (∏ a ∈ U, W j a v (Function.update x i y a)) = ∏ a ∈ U, W j a v (x a) := by
    apply prod_congr rfl
    intro a ha
    rw [Function.update_of_ne (by rintro rfl; contradiction)]
  rw [capped,capped,prod_insert hi,Function.update_self,he,mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (h _ _)
  rw [min_mul_of_nonneg _ _ (hW.lo _ _ _ _)]
  rcases hm j i v y with he | hh
  · rw [he,mul_zero,mul_zero,zero_mul,min_self,min_eq_right (by positivity)]
  exact le_min (le_trans (min_le_left _ _) (le_mul_of_one_le_right (by positivity) hh))
    (le_trans (min_le_right _ _) (mul_comm _ _).le)

omit [Fintype I] in
theorem norm_double (hq : ∀ j v, 0 ≤ q j v) (hW : Matrix W)
    (hm : ∀ i j u v, W i j u v = 0 ∨ 1 ≤ W i j u v)
    (hi : i ∉ U) (x : I → V) (y : V) (j : I) (m : ℝ) :
    norm q W m (Function.update x i y) (insert i U) j ≤ norm q W m x U j * 2 := by
  rw [norm,norm,sum_mul]
  exact sum_le_sum fun v _ => (cap_more hq hW hm hi x y j m v).trans
    (mul_le_mul_of_nonneg_left (hW.hi _ _ _ _) (cap_pos hq hW.lo _ _ _ _ _))

omit [Fintype I] in
theorem norm_zero (h : ∀ j, Dist (q j) k) (W : Table I V) (m : ℝ)
    (x : I → V) (j : I) : norm q W m x ∅ j ≤ 1 := by
  apply le_trans _ (h j).mass.le
  exact sum_le_sum fun v _ => mul_le_of_le_one_right ((h j).nonneg v)
    ((min_le_right _ _).trans (prod_empty.le))

omit [Fintype I] in
theorem norm_same (q : I → V → ℝ) (W : Table I V) (m : ℝ)
    (x : I → V) (hi : i ∉ U) (y : V) (j : I) :
    norm q W m (Function.update x i y) U j = norm q W m x U j := by
  apply sum_congr rfl
  intro v _
  apply capped_same
  intro a ha
  exact Function.update_of_ne (by rintro rfl; contradiction) _ _

end Ramsey.CoreFlow
