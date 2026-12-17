module
public import Ramsey.Channel.Increase

/-! # A logarithmic potential for the dimension of the erased subcode -/

@[expose] public section
noncomputable section
open scoped Classical BigOperators
open Finset Function Module Submodule
namespace Ramsey.Channel
open Threshold

open Real

variable {I : Type} [Fintype I] {C : Code I} {J d : ℝ}

/-- A lower bound on the first generalized support weights of a code. -/
def Growth (C : Code I) (J d : ℝ) : Prop :=
  ∀ U : Code I, U ≤ C → (finrank K U : ℝ) ≤ J → d * finrank K U ≤ (supp U).card

def ψ (C : Code I) (x : I → Bool) : ℝ := log (amount C x + 1)

theorem ψ_mono (C : Code I) : Monotone (ψ C) := by
  intro x y h
  apply Real.log_le_log
  · unfold amount; positivity
  exact add_le_add_left (amount_mono C h) _

theorem ψ_bounds (C : Code I) {p : ℝ} (hp : p ∈ Set.Icc (0:ℝ) 1) :
    0 ≤ avg p (ψ C) ∧ avg p (ψ C) ≤ log (Fintype.card I + 1) := by
  constructor
  · rw [← constant I p 0]
    exact ordered hp fun x => log_nonneg (by unfold amount; simp)
  rw [← constant I p (log _)]
  apply ordered hp
  intro x
  apply Real.log_le_log
  · unfold amount; positivity
  have ht : count C x ≤ Fintype.card I := (support_bound _).trans (card_le_univ _)
  exact add_le_add_left (Nat.cast_le.mpr ht) _

omit [Fintype I] in
theorem block_iff_pos (C : Code I) (x : I → Bool) :
    block C x = true ↔ 0 < count C x := decide_eq_true_iff

variable [DecidableEq I]

theorem drop_log (C : Code I) (x : I → Bool) (i : I) :
    (if active (short C x) i then (1:ℝ) else 0) ≤
      (amount C x + 1) * (ψ C x - ψ C (update x i false)) := by
  rw [ψ,ψ,amount,amount,drop C x i]
  split
  · set a : ℝ := (count C (update x i false) : ℝ) + 1
    have ha : 0 < a := by unfold a; positivity
    have hb : 0 < a+1 := by positivity
    push_cast
    change 1 ≤ (a+1) * (log (a+1) - log a)
    have h := Real.log_le_sub_one_of_pos (div_pos ha hb)
    rw [log_div ha.ne' hb.ne'] at h
    field_simp at h
    linarith
  simp

theorem Growth.local_estimate (h : Growth C J d) (hj : 0 < J) (hd : 0 < d)
    (x : I → Bool) :
    d/2 * (bit (block C x) - J⁻¹ * amount C x) ≤
      ∑ i, (ψ C x - ψ C (update x i false)) := by
  have h₀ : 0 ≤ ∑ i, (ψ C x - ψ C (update x i false)) := sum_nonneg fun i _ =>
    sub_nonneg.mpr (ψ_mono C (update_le x i false (by cases x i <;> decide)))
  have hx : 0 ≤ amount C x := by unfold amount; positivity
  by_cases he : block C x = true
  · rw [bit,ite_eq_left he]
    by_cases he' : amount C x ≤ J
    · have h₁ : 1 ≤ amount C x := by
        have : 1 ≤ count C x := (block_iff_pos C x).mp he
        unfold amount
        exact_mod_cast this
      have h₂ : d * amount C x ≤
          (amount C x + 1) * ∑ i, (ψ C x - ψ C (update x i false)) := by
        apply (h _ (short_le C x) he').trans
        rw [supp,← sum_boole,mul_sum]
        exact sum_le_sum fun i _ => drop_log C x i
      apply le_trans (b:=d/2)
      · exact mul_le_of_le_one_right (by positivity) (sub_le_self _ (by positivity))
      apply le_of_mul_le_mul_left _ (by linarith : 0 < amount C x + 1)
      nlinarith
    apply le_trans _ h₀
    exact mul_nonpos_of_nonneg_of_nonpos (by positivity)
      (sub_nonpos.mpr ((le_inv_mul_iff₀ hj).mpr (by linarith)))
  rw [bit,ite_eq_right he]
  exact le_trans (mul_nonpos_of_nonneg_of_nonpos (by positivity)
    (sub_nonpos.mpr (by positivity))) h₀

theorem Growth.at_bias (h : Growth C J d) (hj : 0 < J) (hd : 0 < d) {p : ℝ}
    (hp : p ∈ Set.Icc (0:ℝ) 1) :
    d/2 * (prob p (block C) - J⁻¹ * avg p (amount C)) ≤ slope (ψ C) p := by
  have hw := ordered hp (h.local_estimate hj hd)
  rw [avg_mul,avg_sub,avg_mul,inside_eq] at hw
  exact hw.trans (mul_le_of_le_one_left (slope_nonneg _ (ψ_mono C) hp) hp.2)

end Ramsey.Channel
