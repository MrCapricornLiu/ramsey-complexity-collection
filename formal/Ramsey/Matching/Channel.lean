module
public import Ramsey.Matching.Views

/-! # A reversible kernel supported on the points light from both sides -/

@[expose] public section
noncomputable section
open Finset Filter Function
open scoped Classical BigOperators
open Ramsey.Guards (mark mark_of mark_not mark_nonneg mark_and mark_mono mark_union
  mark_all mark_sum avg_product avg_update)
open Ramsey.Signed

namespace Ramsey.Matching

variable {s n : ℕ} [NeZero n]

/-- An edge joins the two views of a point, labelled by the missing coordinate. -/
def flux (T : Side s n → Prop) (j : Fin s) (p : State s n) (u : Fin n)
    (q : State s n) : ℝ :=
  𝔼 x, mark (T x) * mark (view p.1 j x = p.2) * mark (x j = u) *
    mark (node (!p.1) j x = q)

def weight (S : Side s n → Prop) (j : Fin s) (p : State s n) : ℝ :=
  mass S j p / (2 * dens S)

def trans (S : Side s n → Prop) (θ : ℝ) (j : Fin s) (p : State s n) (u : Fin n)
    (q : State s n) : ℝ :=
  flux (Light S θ j) j p u q / mass S j p

theorem flux_nonneg {T : Side s n → Prop} {j : Fin s} {p q : State s n} {u : Fin n} :
    0 ≤ flux T j p u q := by
  refine expect_nonneg fun _ _ => mul_nonneg (mul_nonneg (mul_nonneg
    (mark_nonneg _) (mark_nonneg _)) (mark_nonneg _)) (mark_nonneg _)

theorem flux_sum (T : Side s n → Prop) (j : Fin s) (p : State s n) (u : Fin n) :
    ∑ q, flux T j p u q = joint T j p u := by
  simp only [flux, joint, ← expect_sum_comm, ← mul_sum, sum_mark_eq, mul_one]

theorem flux_symm (T : Side s n → Prop) (j : Fin s) (p : State s n) (u : Fin n)
    (q : State s n) : flux T j p u q = flux T j q u p := by
  unfold flux
  refine expect_congr rfl fun x _ => ?_
  obtain ⟨c,a⟩ := p
  obtain ⟨d,b⟩ := q
  cases c <;> cases d <;> simp [node] <;> ring

variable {S : Side s n → Prop} {θ : ℝ} {j : Fin s} {p : State s n}

theorem trans_sum (S : Side s n → Prop) (θ : ℝ) (j : Fin s) (p : State s n) (u : Fin n) :
    ∑ q, trans S θ j p u q = joint (Light S θ j) j p u / mass S j p := by
  simp only [trans, ← sum_div, flux_sum]

theorem light_joint_le (S : Side s n → Prop) (θ : ℝ) (j : Fin s)
    (p : State s n) (u : Fin n) :
    joint (Light S θ j) j p u ≤ joint S j p u :=
  joint_mono (fun _ h => h.1) u

theorem flux_le_mass (S : Side s n → Prop) (θ : ℝ) (j : Fin s)
    (p : State s n) (u : Fin n) (q : State s n) :
    flux (Light S θ j) j p u q ≤ mass S j p := by
  refine (single_le_sum (f := flux (Light S θ j) j p u) (fun _ _ => flux_nonneg)
    (mem_univ q)).trans ?_
  rw [flux_sum]
  exact (light_joint_le S θ j p u).trans (joint_le_mass u)

theorem weight_trans (S : Side s n → Prop) (θ : ℝ) (j : Fin s)
    (p : State s n) (u : Fin n) (q : State s n) :
    weight S j p * trans S θ j p u q =
      flux (Light S θ j) j p u q / (2 * dens S) := by
  unfold weight trans
  by_cases hp : mass S j p = 0
  · have he := le_antisymm ((flux_le_mass S θ j p u q).trans hp.le) flux_nonneg
    simp [he]
  · rw [div_mul_eq_mul_div, mul_div_cancel₀ _ hp]

theorem light_kernel (hS : 0 < dens S) (hθ : 0 ≤ θ) (j : Fin s) :
    Kernel (weight S j) (trans S θ j) θ := by
  constructor
  · intro p
    exact div_nonneg mass_nonneg (by positivity)
  · unfold weight
    rw [← sum_div, sum_mass, div_self (by positivity)]
  · intro p u q
    exact div_nonneg flux_nonneg mass_nonneg
  · intro p
    simp_rw [trans_sum, ← sum_div]
    by_cases hp : 0 < mass S j p
    · rw [div_le_iff₀ hp, one_mul]
      exact (sum_le_sum (fun u _ => light_joint_le S θ j p u)).trans (sum_joint S j p).le
    · simp [le_antisymm (not_lt.mp hp) mass_nonneg]
  · intro p u
    rw [trans_sum]
    by_cases hp : 0 < mass S j p
    · exact (div_le_iff₀ hp).mpr (joint_light S j p u hθ)
    · rwa [le_antisymm (not_lt.mp hp) mass_nonneg, div_zero]
  · intro p u q
    rw [weight_trans, weight_trans, flux_symm]

theorem flux_eval_row (T : Side s n → Prop) (j : Fin s) (p : State s n)
    (F : Fin n → State s n → ℝ) :
    (∑ u, ∑ q, flux T j p u q * F u q) =
      𝔼 x, mark (T x) * mark (view p.1 j x = p.2) * F (x j) (node (!p.1) j x) := by
  simp only [flux, expect_mul, ← expect_sum_comm]
  refine expect_congr rfl fun x _ => ?_
  simp_rw [mul_assoc, ← mul_sum, sum_mark_eval]

theorem flux_eval (T : Side s n → Prop) (j : Fin s)
    (F : State s n → Fin n → State s n → ℝ) :
    (∑ p, ∑ u, ∑ q, flux T j p u q * F p u q) =
      𝔼 x, mark (T x) * ∑ c, F (node c j x) (x j) (node (!c) j x) := by
  simp_rw [flux_eval_row, ← expect_sum_comm]
  refine expect_congr rfl fun x _ => ?_
  rw [Fintype.sum_prod_type]
  simp only [mul_assoc, ← mul_sum]
  congr 1
  refine sum_congr rfl fun c _ => ?_
  exact sum_mark_eval (view c j x) (fun a => F (c,a) (x j) (node (!c) j x))

/-- The kernel form is exactly the signed product of the two view functions,
averaged over the light points and normalized by the original mass. -/
theorem channel_form (hS : 0 < dens S) (θ : ℝ) (j : Fin s) (b : Fin n → Bool)
    (f : State s n → ℝ) :
    dens S * form (weight S j) f (op (trans S θ j) b f) =
      𝔼 x, mark (Light S θ j x) * (spin (b (x j)) *
        f (node false j x) * f (node true j x)) := by
  let F (p : State s n) (u : Fin n) (q : State s n) := spin (b u) * f p * f q
  have e₁ : (2 * dens S) * form (weight S j) f (op (trans S θ j) b f) =
      ∑ p, ∑ u, ∑ q, flux (Light S θ j) j p u q * F p u q := by
    simp only [form, op, mul_sum]
    refine sum_congr rfl fun p _ => sum_congr rfl fun u _ => sum_congr rfl fun q _ => ?_
    have he : (2 * dens S) * (weight S j p * trans S θ j p u q) =
        flux (Light S θ j) j p u q := by
      rw [weight_trans, mul_div_cancel₀ _ (by positivity)]
    unfold F
    linear_combination (spin (b u) * f p * f q) * he
  rw [flux_eval] at e₁
  apply mul_left_cancel₀ (by norm_num : (2:ℝ) ≠ 0)
  rw [← mul_assoc, e₁, mul_expect]
  refine expect_congr rfl fun x _ => ?_
  simp only [F, Fintype.sum_bool, Bool.not_true, Bool.not_false]
  ring

end Ramsey.Matching
