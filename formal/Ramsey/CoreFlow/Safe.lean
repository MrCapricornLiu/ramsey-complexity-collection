module
public import Ramsey.CoreFlow.SetUp

/-! # Safe marginals and the accepted draws -/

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

variable {t : ℝ} {y : V}

omit [Fintype V] in
theorem inv_factor (ht : 0 ≤ τ) (ht' : τ ≤ 1/2) (hu : 1-τ ≤ t) :
    0 < t ∧ 1 ≤ factor τ * t := by
  constructor
  · linarith
  exact le_trans (b:=factor τ * (1-τ))
    (by unfold factor; nlinarith) (mul_le_mul_of_nonneg_left hu (zero_le_one.trans (factor_ge ht)))

theorem trim_prob (ht : 0 ≤ τ) (ht' : τ ≤ 1/2)
    (hb : 1-τ ≤ total L p b j) (hp : ∀ v, 0 ≤ p j v) :
    (∑ v, trim L p b j v) = 1 ∧
    ∀ v, 0 ≤ trim L p b j v ∧ trim L p b j v ≤ factor τ * p j v ∧
      (trim L p b j v ≠ 0 → b j v ≤ L) := by
  obtain ⟨h,h'⟩ := inv_factor ht ht' hb
  constructor
  · unfold trim; rw [← sum_div]; exact div_self h.ne'
  intro v
  unfold trim keep
  specialize hp v
  split
  · refine ⟨div_nonneg hp h.le,(div_le_iff₀ h).mpr ?_,fun _ => by assumption⟩
    linarith only [mul_le_mul_of_nonneg_right h' hp]
  have := factor_ge ht
  simp only [zero_div]
  exact ⟨le_rfl,mul_nonneg (by linarith) hp,fun h => (h rfl).elim⟩

theorem clean_bound (ht : 0 ≤ τ) (ht' : τ ≤ 1/2)
    (hy : y ∈ clean W B p b S i L τ) (hW : Matrix W)
    (hs : Safe p b H L k S) (hj : j ∈ S.erase i) (v : V) :
    trim L (raw W p i y) (addMark B b i y) j v ≤ factor τ * (p j v * W j i v y) :=
  ((trim_prob ht ht' ((mem_filter.mp hy).2 j hj)
    (fun w => mul_nonneg ((hs.prob j (mem_of_mem_erase hj)).nonneg w)
      (hW.lo _ _ _ _))).2 v).2.1

theorem safe_step (ht : 0 ≤ τ) (ht' : τ ≤ 1/2)
    (hy : y ∈ clean W B p b S i L τ) (hW : Integral W B)
    (hs : Safe p b H L k S) (hh : 0 ≤ H) (hlim : factor τ * H * (2:ℝ)^L ≤ k) :
    Safe (trim L (raw W p i y) (addMark B b i y)) (addMark B b i y)
      (factor τ * H) L k (S.erase i) := by
  let q := trim L (raw W p i y) (addMark B b i y)
  have hf := zero_le_one.trans (factor_ge ht)
  have hp (j : I) (hj : j ∈ S.erase i) :=
    trim_prob ht ht' ((mem_filter.mp hy).2 j hj)
      (fun w => mul_nonneg ((hs.prob j (mem_of_mem_erase hj)).nonneg w)
        (hW.wt.lo _ _ _ _))
  have hs' (j : I) (hj : j ∈ S.erase i) (v : V) :
      q j v ≤ factor τ * H * (2:ℝ)^(addMark B b i y j v) := by
    apply le_trans ((hp j hj).2 v).2.1
    rw [raw,addMark,Real.rpow_add (by norm_num)]
    by_cases he : W j i v y = 0
    · rw [he,mul_zero,mul_zero]; positivity
    rw [hW.power _ _ _ _ he,hW.symm j i]
    have ha := mul_le_mul_of_nonneg_right (hs.small j (mem_of_mem_erase hj) v)
      (by positivity : 0 ≤ (2:ℝ)^B i j y v)
    linarith only [mul_le_mul_of_nonneg_left ha hf]
  refine ⟨?_,hs',fun j hj v => ((hp j hj).2 v).2.2⟩
  intro j hj
  refine ⟨(hp j hj).1,fun v => ((hp j hj).2 v).1,?_⟩
  intro v
  by_cases he : q j v = 0
  · exact he.le.trans (le_trans (by positivity) hlim)
  exact (hs' j hj v).trans ((mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_exponent_le (by norm_num) (((hp j hj).2 v).2.2 he))
    (mul_nonneg hf hh)).trans hlim)

end Ramsey.CoreFlow
