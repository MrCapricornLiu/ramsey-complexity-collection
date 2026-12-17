module
public import Ramsey.CoreFlow.Drift
public import Ramsey.CoreFlow.Safe

/-! # A rejected draw pays for its lost mass -/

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

variable {y : V}

theorem excluded (hW : Integral W B) (hθ : 0 ≤ θ) (hj : j ∈ S)
    (hs : ∀ j ∈ S, ∀ v, 0 ≤ p j v) (π : I → ℕ) (L : ℝ) (b : I → V → ℝ) :
    (∑ v, p j v) ≤ total L p b j + row W B p b π S θ L j := by
  have ht := tilt_nonneg hθ
  unfold total row
  rw [← sum_add_distrib]
  apply sum_le_sum
  intro v _
  have h := hs j hj v
  unfold keep credit
  split
  · exact le_add_of_nonneg_right (by positivity)
  rename_i h'
  rw [zero_add]
  apply le_mul_of_one_le_right h
  apply Real.one_le_exp
  apply add_nonneg (mul_nonneg hθ (sub_nonneg.mpr (le_of_not_ge h')))
  exact mul_nonneg ht (predicted_nonneg hW (fun l hl => hs _ (before_spec _ _ _ hl)) _ _)

theorem fee_lo (hW : Integral W B) (hs : Safe p b H L k S) (hj : j ∈ S.erase i)
    (y : V) (θ : ℝ) (π : I → ℕ) :
    0 ≤ fee W B p b π S θ L i y j :=
  add_nonneg (row_lo (raw_nonneg hW hs.prob i y j (mem_of_mem_erase hj)) _ _ _ _ _ _ _)
    (abs_nonneg _)

theorem cost_lo (hW : Integral W B) (hs : Safe p b H L k S)
    (i : I) (y : V) (θ : ℝ) (π : I → ℕ) :
    0 ≤ cost W B p b π S θ L i y :=
  sum_nonneg fun _ hj => fee_lo hW hs hj _ _ _

theorem rejects (hW : Integral W B) (hs : Safe p b H L k S)
    (hy : y ∉ clean W B p b S i L τ) (hθ : 0 ≤ θ) (π : I → ℕ) :
    τ ≤ cost W B p b π S θ L i y := by
  simp only [clean,mem_filter,mem_univ,true_and] at hy
  push Not at hy
  obtain ⟨j,hj,h⟩ := hy
  apply le_trans _ (single_le_sum
    (f:=fee W B p b π S θ L i y) (fun _ h => fee_lo hW hs h _ _ _) hj)
  have he := excluded hW hθ hj
    (fun _ h => raw_nonneg hW hs.prob i y _ (mem_of_mem_erase h))
    π L (addMark B b i y)
  unfold fee
  linarith only [he,h,neg_le_abs ((∑ v, raw W p i y j v)-1)]

end Ramsey.CoreFlow
