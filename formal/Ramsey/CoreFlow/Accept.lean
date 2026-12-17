module
public import Ramsey.CoreFlow.Exclude

/-! # Renormalizing the surviving marginals -/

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

variable {y : V}

omit [Fintype I] in
theorem swell_ge (hθ : 0 ≤ θ) (ht : 0 ≤ τ) (h : ℕ) : 1 ≤ swell h θ τ := by
  have ha := tilt_nonneg hθ
  have h1 := factor_ge ht
  exact one_le_mul_of_one_le_of_one_le h1
    (Real.one_le_exp (mul_nonneg (by positivity) (sub_nonneg.mpr h1)))

theorem credit_accepted (hW : Integral W B) (hs : Safe p b H L k S)
    (ht : 0 ≤ τ) (ht' : τ ≤ 1/2) (hy : y ∈ clean W B p b S i L τ)
    (hj : j ∈ S.erase i) (v : V) (hθ : 0 ≤ θ) (π : I → ℕ) :
    let a := raw W p i y
    let c := addMark B b i y
    credit W B (trim L a c) c π (S.erase i) θ L j v ≤
      swell n θ τ * credit W B a c π (S.erase i) θ L j v := by
  intro a c
  have hf := factor_ge ht
  have ha := tilt_nonneg hθ
  have h0 : 0 ≤ factor τ := zero_le_one.trans hf
  have hp := raw_nonneg hW hs.prob i y j (mem_of_mem_erase hj) v
  let U := before π (S.erase i) j
  have h1 : forecast W B (trim L a c) U j v ≤ factor τ * forecast W B a U j v :=
    predicted_mono hW
      (fun l hl u => clean_bound ht ht' hy hW.wt hs (before_spec _ _ _ hl) u) j v
  have h2 : forecast W B a U j v ≤ 4 * (n:ℝ) :=
    raw_bound hW (fun l hl => hs.prob l (mem_of_mem_erase (before_spec _ _ _ hl))) _ _ _ _
  have he : expo W B (trim L a c) c π (S.erase i) θ L j v ≤
      4*(n:ℝ)*tilt θ*(factor τ - 1) + expo W B a c π (S.erase i) θ L j v := by
    unfold expo
    linarith only [mul_le_mul_of_nonneg_left h1 ha,
      mul_le_mul_of_nonneg_left h2 (mul_nonneg ha (sub_nonneg.mpr hf))]
  rw [credit,credit,swell,mul_mul_mul_comm,← Real.exp_add]
  exact mul_le_mul (clean_bound ht ht' hy hW.wt hs hj v) (Real.exp_le_exp.mpr he)
    (Real.exp_pos _).le (mul_nonneg h0 hp)

theorem accepts (hW : Integral W B) (hs : Safe p b H L k S)
    (ht : 0 ≤ τ) (ht' : τ ≤ 1/2) (hy : y ∈ clean W B p b S i L τ)
    (hθ : 0 ≤ θ) (π : I → ℕ) :
    let a := raw W p i y
    let c := addMark B b i y
    pot W B (trim L a c) c π (S.erase i) θ L ≤
      swell n θ τ * cost W B p b π S θ L i y := by
  intro a c
  rw [cost,mul_sum]
  apply sum_le_sum
  intro j hj
  apply le_trans _ (mul_le_mul_of_nonneg_left
    (le_add_of_nonneg_right (abs_nonneg _)) (zero_le_one.trans (swell_ge hθ ht n)))
  rw [row,mul_sum]
  exact sum_le_sum fun v _ => credit_accepted hW hs ht ht' hy hj v hθ π

end Ramsey.CoreFlow
