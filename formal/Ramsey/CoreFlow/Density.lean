module
public import Ramsey.CoreFlow.Positive
public import Ramsey.CoreCost.Split

/-! # Terminal densities and their exact multiplicative loss -/

@[expose] public section
noncomputable section
open scoped Classical BigOperators
open Function Finset Filter
namespace Ramsey.CoreFlow

open CoreCost UniformMatrix

variable {I V : Type} [Fintype I] [Fintype V]
  {W B : Table I V} {k A η D : ℝ} {x z : I → V} {p : I → V → ℝ}
  {w : (I → V) → ℝ} {S : Finset I}

omit [Fintype I] [Fintype V] in
theorem bound_child {i : I} {q : I → V → ℝ} (h : ∀ j ∈ S, q j (z j) ≤ A * (p j (z j) * (2:ℝ)^sample B z i j))
    (hp : ∀ j ∈ S, 0 < q j (z j)) :
    (∏ j ∈ S, q j (z j)) ≤ A^S.card * ((∏ j ∈ S, p j (z j)) *
      (2:ℝ)^load (sample B z) S i) := by
  have hb := prod_le_prod₀ (fun j hj => (hp j hj).le) h
  rw [prod_mul_distrib,prod_const,prod_mul_distrib] at hb
  rwa [load,Real.rpow_sum_of_pos (by norm_num)]

omit [Fintype I] in
theorem Flow.density (h : Flow W k A S x p w) (hW : Matrix W) (hA : 1 ≤ A)
    (hk : Kernel (sample B z)) (hw : ∀ i j u v, W i j u v ≠ 0 → W i j u v = (2:ℝ)^(B i j u v))
    (hz : w z ≠ 0) :
    w z ≤ A^(S.card^2) * (∏ i ∈ S, p i (z i)) * (2:ℝ)^CoreCost.mass (sample B z) S := by
  have ha : 0 ≤ A := le_trans zero_le_one hA
  induction h with
  | done x p =>
    simp only [point,flag,prod_empty,card_empty,CoreCost.mass,sum_empty,zero_div,Real.rpow_zero]
    split <;> norm_num
  | @step S x p i hi hp s q w dom tail ih =>
    obtain ⟨hs,he⟩ := step_value tail hz
    have hg := (Flow.step hi hp s q w dom tail).positive hW hz
    rw [he] at hz ⊢
    have hh := right_ne_zero_of_mul hz
    have h' (j : I) (hj : j ∈ S.erase i) :
        q (z i) j (z j) ≤ A * (p j (z j) * (2:ℝ)^sample B z i j) := by
      rw [sample,← hw _ _ _ _ (hg.2 i hi j (mem_of_mem_erase hj)),hW.symm]
      exact dom _ hs j hj _
    have hj := bound_child h' ((tail _ hs).positive hW hh).1
    have hp' := (hp _ hi).nonneg (z i)
    have ho : 0 ≤ ∏ j ∈ S.erase i, p j (z j) :=
      prod_nonneg fun j hj => (hp j (mem_of_mem_erase hj)).nonneg _
    apply (mul_le_mul_of_nonneg_left (ih _ hs hh) hp').trans
    have hh₁ := mass_insert hk (notMem_erase i S)
    rw [insert_erase hi] at hh₁
    have hA' : A^((S.erase i).card^2) * A^(S.erase i).card ≤ A^(S.card^2) := by
      rw [← pow_add]
      apply pow_le_pow_right₀ hA
      nth_rw 1 [← card_erase_add_one hi]
      nlinarith
    refine le_trans (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hj (by positivity)) (by positivity))
      hp') ?_
    rw [hh₁,Real.rpow_add (by norm_num),← mul_prod_erase S _ hi]
    calc
      _ = (A^((S.erase i).card^2) * A^(S.erase i).card) *
          (p i (z i) * (∏ j ∈ S.erase i, p j (z j))) *
          ((2:ℝ)^CoreCost.mass (sample B z) (S.erase i) * (2:ℝ)^load (sample B z) (S.erase i) i) := by ring
      _ ≤ _ := by gcongr

theorem data : DataGoal := by
  intro I V _ _ W B k A hm hA hk hw x p w h
  have ha : 0 ≤ A := by linarith
  refine ⟨h.nonneg,h.mass,fun i => (h.atom i (mem_univ _)).nonneg,hm.lo,by positivity,?_,?_⟩
  · intro z hz
    exact ⟨hk z,fun i j _ => hw i j _ _ ((h.positive hm hz).2 i (mem_univ _) j (mem_univ _))⟩
  intro z hz
  simpa only [card_univ] using h.density hm hA (hk z) hw hz

end Ramsey.CoreFlow
