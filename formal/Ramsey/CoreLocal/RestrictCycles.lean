module
public import Ramsey.CoreLocal.Restriction

/-! # Four independent restrictions change the mixed cycle density by at most 8χ -/

@[expose] public section
noncomputable section
open Finset
open scoped Classical BigOperators
namespace Ramsey.CoreLocal

open CoreCost CoreFlow UniformMatrix

variable {I V : Type} [Fintype V] {p q : I → V → ℝ} {χ : ℝ}

private def Compared (x y t : ℝ) : Prop := |y| ≤ 1 ∧ x ≤ y+t

private theorem next_test (hp : ProductLaw p) (hq : ProductLaw q) (hχ : 0 ≤ χ)
    (hχ' : χ < 1) (hd : ∀ i v, q i v ≤ p i v/(1-χ)) (i : I)
    {f g : V → ℝ} {t : ℝ} (hf : ∀ v, Compared (f v) (g v) t) :
    Compared (∑ v, q i v * f v) (∑ v, p i v * g v) (t+2*χ) := by
  constructor
  · refine (abs_sum_le_sum_abs _ _).trans (le_trans ?_ (hp.mass i).le)
    refine sum_le_sum fun v _ => ?_
    rw [abs_mul, abs_of_nonneg (hp.nonneg i v)]
    exact mul_le_of_le_one_right (hp.nonneg i v) (hf v).1
  · have h₁ := restrict_mean hq hχ hχ' hd i (fun v => g v + 1)
      (fun v => by constructor <;> linarith only [abs_le.mp (hf v).1])
    have h₂ := sum_le_sum (s := univ) fun v _ =>
      mul_le_mul_of_nonneg_left (hf v).2 (hq.nonneg i v)
    simp only [mul_add, mul_one, sum_add_distrib, ← sum_mul, hq.mass, hp.mass] at h₁ h₂
    linarith only [h₁,h₂]

variable {U : Table I V}

private theorem restrict_lifted (hp : ProductLaw p) (hq : ProductLaw q)
    (hχ : 0 ≤ χ) (hχ' : χ < 1) (hd : ∀ i v, q i v ≤ p i v/(1-χ))
    (hu : ∀ i j a b, |U i j a b| ≤ 1) (i j l r : I) :
    lifted q U i j l r ≤ lifted p U i j l r + 8*χ := by
  have h : Compared (lifted q U i j l r) (lifted p U i j l r) (0+2*χ+2*χ+2*χ+2*χ) := by
    unfold lifted
    refine next_test hp hq hχ hχ' hd i fun a => next_test hp hq hχ hχ' hd j fun b =>
      next_test hp hq hχ hχ' hd l fun c => next_test hp hq hχ hχ' hd r fun d => ?_
    refine ⟨?_, by simp⟩
    rw [abs_mul, abs_mul, abs_mul]
    exact (mul_le_of_le_one_right (by positivity) (hu r i d a)).trans
      ((mul_le_of_le_one_right (by positivity) (hu l r c d)).trans
        ((mul_le_of_le_one_right (by positivity) (hu j l b c)).trans (hu i j a b)))
  linarith only [h.2]

theorem restrict_cycles [Fintype I] [Nonempty I] (hp : ProductLaw p) (hq : ProductLaw q)
    (hχ : 0 ≤ χ) (hχ' : χ < 1) (hd : ∀ i v, q i v ≤ p i v/(1-χ))
    (hu : ∀ i j a b, |U i j a b| ≤ 1) :
    mixedC4 q U ≤ mixedC4 p U + 8*χ := by
  calc
    _ ≤ 𝔼 i, 𝔼 j, 𝔼 l, 𝔼 r, (lifted p U i j l r + 8*χ) :=
      expect_le_expect fun i _ => expect_le_expect fun j _ => expect_le_expect fun l _ =>
        expect_le_expect fun r _ => restrict_lifted hp hq hχ hχ' hd hu i j l r
    _ = _ := by simp only [mixedC4, expect_add_distrib, Fintype.expect_const]

end Ramsey.CoreLocal
