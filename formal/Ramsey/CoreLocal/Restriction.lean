module
public import Ramsey.CoreLocal.TrimGoal

/-! # Restriction of a probability law to high-mass label sets -/

@[expose] public section
noncomputable section
open Finset
open scoped Classical BigOperators
namespace Ramsey.CoreLocal

open CoreCost CoreFlow UniformMatrix

open CorePartition

variable {I V : Type} [Fintype V] {p q : I → V → ℝ} {T : I → Finset V} {χ H₀ : ℝ}

theorem restrict_dom (hp : ProductLaw p) (hχ : χ < 1) (ht : ∀ i, 1-χ ≤ ∑ v ∈ T i, p i v)
    (i : I) (v : V) : restrict p T i v ≤ p i v/(1-χ) := by
  unfold CorePartition.restrict
  split
  · exact div_le_div_of_nonneg_left (hp.nonneg i v) (sub_pos.mpr hχ) (ht i)
  · exact div_nonneg (hp.nonneg i v) (sub_pos.mpr hχ).le

theorem restrict_dist (hp : ∀ i, Dist (p i) H₀) (hχ : χ < 1)
    (ht : ∀ i, 1-χ ≤ ∑ v ∈ T i, p i v) (i : I) : Dist (restrict p T i) (H₀ / (1-χ)) := by
  have hpos := lt_of_lt_of_le (sub_pos.mpr hχ) (ht i)
  constructor
  · simp only [CorePartition.restrict, sum_ite_mem, univ_inter, ← sum_div, div_self hpos.ne']
  · intro v
    unfold CorePartition.restrict
    split
    · exact div_nonneg ((hp i).nonneg v) hpos.le
    · exact le_rfl
  · intro v
    exact (restrict_dom (productLaw_of_dist hp) hχ ht i v).trans
      (div_le_div_of_nonneg_right ((hp i).atom v) (sub_pos.mpr hχ).le)

/-- A bounded nonnegative test gains at most 2χ in expectation. -/
theorem restrict_mean (hq : ProductLaw q) (hχ : 0 ≤ χ) (hχ' : χ < 1)
    (hd : ∀ i v, q i v ≤ p i v/(1-χ)) (i : I) (f : V → ℝ)
    (hf : ∀ v, 0 ≤ f v ∧ f v ≤ 2) :
    (∑ v, q i v * f v) ≤ (∑ v, p i v * f v) + 2*χ := by
  have h₁ : (∑ v, q i v * f v) ≤ 2 := by
    have h := sum_le_sum (s := univ) fun v _ =>
      mul_le_mul_of_nonneg_left (hf v).2 (hq.nonneg i v)
    rwa [← sum_mul, hq.mass, one_mul] at h
  have h₂ : (1-χ)*(∑ v, q i v * f v) ≤ ∑ v, p i v * f v := by
    rw [mul_sum]
    refine sum_le_sum fun v _ => ?_
    rw [← mul_assoc, mul_comm (1-χ)]
    exact mul_le_mul_of_nonneg_right ((le_div_iff₀ (sub_pos.mpr hχ')).mp (hd i v)) (hf v).1
  linarith only [h₂, mul_le_mul_of_nonneg_right h₁ hχ]

end Ramsey.CoreLocal
