module
public import Ramsey.UniformMatrix.Rectangles
public import Ramsey.Mass.Tail

/-! # A weighted exponential moment for all signed rectangles -/

@[expose] public section
noncomputable section
open Finset
open scoped Classical BigOperators
namespace Ramsey.UniformMatrix

open Real

variable {V : Type} [Fintype V]

private def tilt (t : ℝ) (z : Test V) (w : V × V → Bool) :=
  exp ((length z : ℝ) * t * ((spin ∘ w) ⬝ᵥ atom z - t))

private theorem variance (z : Test V) (t : ℝ) :
    (∑ p, (((length z : ℝ) * t) * atom z p) ^ 2 / 2) ≤ (length z : ℝ) * t^2 / 2 := by
  simp only [mul_pow, ← sum_div, ← mul_sum, atom_sq]
  by_cases hl : length z = 0
  · simp [hl]
  by_cases hc : (cells z).card = 0
  · simp only [hc, Nat.cast_zero, zero_mul, zero_div, mul_zero]
    positivity
  have hl' : (length z : ℝ) ≠ 0 := by exact_mod_cast hl
  have hc' : ((cells z).card : ℝ) ≠ 0 := by exact_mod_cast hc
  exact le_of_eq (by field_simp)

/-- Each exponential is charged to a pair of subsets with a factor
`exp(-t²/2)` per selected row and per selected column. -/
private theorem tilt_moment [DecidableEq (V × V)] (t : ℝ) (z : Test V) :
    (𝔼 w, tilt t z w) ≤ exp (-(t^2)/2) ^ length z := by
  let d := (length z : ℝ) * t
  let a := fun p => d * atom z p
  have hs (b : Bool) : spin b = 2 * flag (b = true) - 1 := by
    cases b <;> norm_num [spin, flag]
  have eq (w : V × V → Bool) : tilt t z w =
      exp (∑ p, (2 * flag (w p = true) - 1) * a p) * exp (-(d*t)) := by
    unfold tilt
    rw [← exp_add, mul_sub]
    change exp (d * ((spin ∘ w) ⬝ᵥ atom z) - d*t) = _
    rw [sub_eq_add_neg]
    congr 2
    rw [dotProduct, mul_sum]
    apply sum_congr rfl
    intro p _
    simp only [Function.comp_apply, hs, a]
    ring
  simp_rw [eq, ← expect_mul]
  refine (mul_le_mul_of_nonneg_right (Mass.sign_moment true a) (exp_pos _).le).trans ?_
  rw [← exp_add, ← exp_nat_mul, exp_le_exp]
  have hv : (∑ p, a p ^ 2 / 2) ≤ (length z : ℝ) * t^2 / 2 := variance z t
  unfold d
  linarith only [hv]

private theorem dominate (t : ℝ) (ht : 1 ≤ t) (z : Test V) (w : V × V → Bool) :
    (spin ∘ w) ⬝ᵥ atom z ≤ t + tilt t z w := by
  have he : 0 < tilt t z w := exp_pos _
  by_cases h : (spin ∘ w) ⬝ᵥ atom z ≤ t
  · linarith
  have hl : 1 ≤ (length z : ℝ) := by
    by_contra! hf
    have hf' : length z < 1 := by exact_mod_cast hf
    have hb : z.2.1 = ∅ := card_eq_zero.mp (by unfold length at hf'; omega)
    rw [dot_atom] at h
    simp [cells, hb] at h
    linarith
  have hd : 1 ≤ (length z : ℝ) * t := one_le_mul_of_one_le_of_one_le hl ht
  have hpos := sub_nonneg.mpr (le_of_not_ge h)
  have hmul := mul_le_mul_of_nonneg_right hd hpos
  unfold tilt
  linarith only [hmul, add_one_le_exp ((length z : ℝ) * t * ((spin ∘ w) ⬝ᵥ atom z - t))]

private theorem total_charge (V : Type) [Fintype V] {q : ℝ}
    (hq : 0 ≤ q) (h : (Fintype.card V : ℝ) * q ≤ 1) :
    (∑ z : Test V, q ^ length z) ≤ 2 * (exp 1)^2 := by
  have he : (∑ B : Finset V, q ^ B.card) = (1 + q)^Fintype.card V := by
    have eq := prod_one_add (s := (univ : Finset V)) (f := fun _ => q)
    simpa only [prod_const, card_univ, powerset_univ] using eq.symm
  have hb : (1 + q)^Fintype.card V ≤ exp 1 := by
    calc
      _ ≤ (exp q)^Fintype.card V :=
        pow_le_pow_left₀ (by positivity) (by simpa only [add_comm] using add_one_le_exp q) _
      _ ≤ _ := by rw [← exp_nat_mul, exp_le_exp]; exact h
  simp only [Test, Fintype.sum_prod_type, Fintype.sum_bool, length, pow_add, ← mul_sum,
    ← sum_mul, he, ← two_mul, ← sq]
  gcongr

/-- The test family contains every ordered rectangle and both signs.
The estimate covers all side lengths in one expectation. -/
theorem complexity_bound (V : Type) [Fintype V] (t : ℝ)
    (ht : 1 ≤ t) (he : 2 * (exp 1)^2 ≤ t)
    (hn : (Fintype.card V : ℝ) * exp (-(t^2)/2) ≤ 1) :
    complexity (tests V) ≤ 2*t := by
  let : DecidableEq (V × V) := Classical.decEq _
  calc
    _ ≤ 𝔼 w, (t + ∑ z : Test V, tilt t z w) := by
      refine expect_le_expect fun w _ => tests_support_le _ (fun z => ?_)
      refine (dominate t ht z w).trans (add_le_add le_rfl ?_)
      exact single_le_sum (f := fun u => tilt t u w) (fun _ _ => (exp_pos _).le) (mem_univ z)
    _ ≤ t + ∑ z : Test V, exp (-(t^2)/2) ^ length z := by
      rw [expect_add_distrib, Fintype.expect_const, expect_sum_comm]
      exact add_le_add le_rfl (sum_le_sum (fun z _ => tilt_moment t z))
    _ ≤ _ := by linarith only [total_charge V (exp_pos _).le hn, he]

end Ramsey.UniformMatrix
