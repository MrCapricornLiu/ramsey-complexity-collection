module
public import Ramsey.CoreFlow.RawMoment

/-! # Total expense in one step of the partial law -/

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

variable [Fintype I]
local notation "n" => Fintype.card I
local notation "J" => exp (θ+4*(n:ℝ)*tilt θ)

def row (W B : Table I V) (p b : I → V → ℝ) (π : I → ℕ)
    (S : Finset I) (θ L : ℝ) (j : I) :=
  ∑ v, credit W B p b π S θ L j v

def fee (W B : Table I V) (p b : I → V → ℝ) (π : I → ℕ)
    (S : Finset I) (θ L : ℝ) (i : I) (y : V) (j : I) :=
  row W B (raw W p i y) (addMark B b i y) π (S.erase i) θ L j +
    |(∑ v, raw W p i y j v) - 1|

def cost (W B : Table I V) (p b : I → V → ℝ) (π : I → ℕ)
    (S : Finset I) (θ L : ℝ) (i : I) (y : V) :=
  ∑ j ∈ S.erase i, fee W B p b π S θ L i y j

omit [Fintype I] in
theorem row_lo (hp : ∀ v, 0 ≤ p j v) (W B : Table I V) (S : Finset I) (π : I → ℕ)
    (θ L : ℝ) (b : I → V → ℝ) :
    0 ≤ row W B p b π S θ L j :=
  sum_nonneg fun v _ => mul_nonneg (hp v) (Real.exp_pos _).le

omit [Fintype I] in
theorem pot_lo (hs : Safe p b H L k S) (W B : Table I V) (π : I → ℕ) (θ : ℝ) :
    0 ≤ pot W B p b π S θ L :=
  sum_nonneg fun j hj => row_lo (hs.prob j hj).nonneg _ _ _ _ _ _ _

theorem fee_mean (hW : Integral W B) (hc : CutAll W k η D)
    (hs : Safe p b H L k S) (he : 0 ≤ η+D*k)
    (hf : First S π i) (hj : j ∈ S.erase i) (hθ : 0 ≤ θ) :
    (∑ y, p i y * fee W B p b π S θ L i y j) ≤
    row W B p b π S θ L j + (1+(1+4*(n:ℝ)*tilt θ)*J)*(η+D*k) := by
  have hi := hs.prob i hf.key
  have hl := hs.prob j (mem_of_mem_erase hj)
  have hne := ne_of_mem_erase hj
  have h1 := row_abs hi hl (hc i j hne.symm)
  have h2 := row_abs hl hi (hc j i hne)
  simp only [fee,mul_add,sum_add_distrib,row,mul_sum]
  rw [sum_comm]
  apply le_trans (add_le_add (sum_le_sum fun v _ => raw_credit hW hc hs he hf hj v hθ) h2)
  simp only [sum_add_distrib,mul_add,mul_left_comm (p j _) J,← mul_sum,← sum_mul,hl.mass]
  linarith only [mul_le_mul_of_nonneg_left h1 (Real.exp_pos (θ+4*(n:ℝ)*tilt θ)).le]

theorem cost_mean (hW : Integral W B) (hc : CutAll W k η D)
    (hs : Safe p b H L k S) (he : 0 ≤ η+D*k)
    (hf : First S π i) (hθ : 0 ≤ θ) :
    (∑ y, p i y * cost W B p b π S θ L i y) ≤
    pot W B p b π S θ L + drift n θ (η+D*k) := by
  have ht := tilt_nonneg hθ
  simp only [cost,mul_sum]
  rw [sum_comm]
  apply le_trans (sum_le_sum fun j hj => fee_mean hW hc hs he hf hj hθ)
  rw [sum_add_distrib,sum_const,nsmul_eq_mul]
  apply add_le_add
  · exact sum_le_sum_of_subset_of_nonneg (erase_subset _ _) fun j hj _ =>
      row_lo (hs.prob _ hj).nonneg _ _ _ _ _ _ _
  have hc' : ((S.erase i).card:ℝ) ≤ n := by exact_mod_cast card_le_univ (S.erase i)
  rw [drift,mul_assoc (n:ℝ)]
  exact mul_le_mul_of_nonneg_right hc' (by positivity)

end Ramsey.CoreFlow
