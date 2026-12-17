module
public import Ramsey.Matching.Kernel

/-! # Conditional masses at the two ends of a labelled edge -/

@[expose] public section
noncomputable section
open Finset Filter Function
open scoped Classical BigOperators
open Ramsey.Guards (mark mark_of mark_not mark_nonneg mark_and mark_mono mark_union
  mark_all mark_sum avg_product avg_update)
open Ramsey.Signed

namespace Ramsey.Matching

variable {s n : ℕ}

theorem sum_mark_eval {A : Type} [Fintype A] (a : A) (f : A → ℝ) :
    (∑ z, mark (a = z) * f z) = f a := by
  rw [Fintype.sum_eq_single a]
  · rw [mark_of rfl, one_mul]
  · intro z hz
    rw [mark_not (Ne.symm hz), zero_mul]

theorem sum_mark_eq {A : Type} [Fintype A] (a : A) :
    (∑ z : A, mark (a = z)) = 1 := by
  simpa only [mul_one] using sum_mark_eval a (fun _ => 1)

def dens (S : Side s n → Prop) : ℝ := 𝔼 x, mark (S x)

theorem dens_nonneg (S : Side s n → Prop) : 0 ≤ dens S :=
  expect_nonneg fun _ _ => mark_nonneg _

theorem dens_mono {S T : Side s n → Prop} (h : ∀ x, S x → T x) : dens S ≤ dens T :=
  expect_le_expect fun x _ => mark_mono (h x)

/-- False reads the prefix and true reads the suffix. -/
def before (c : Bool) (i j : Fin s) : Prop := if c then j < i else i < j

theorem before_asymm {c : Bool} {i j : Fin s} (h : before c i j) :
    ¬ before c j i := by
  cases c <;> simp [before] at * <;> exact h.le

abbrev State (s n : ℕ) := Bool × Side s n

theorem card_state (s n : ℕ) : Fintype.card (State s n) = 2 * n^s := by
  simp [State, Side]

variable [NeZero n]

/-- Padding by zeros lets each of the two views live in the same finite type. -/
def view (c : Bool) (j : Fin s) (x : Side s n) : Side s n :=
  fun i => if before c i j then x i else 0

def node (c : Bool) (j : Fin s) (x : Side s n) : State s n :=
  (c, view c j x)

def mass (S : Side s n → Prop) (j : Fin s) (p : State s n) : ℝ :=
  𝔼 x, mark (S x) * mark (view p.1 j x = p.2)

def joint (S : Side s n → Prop) (j : Fin s) (p : State s n) (u : Fin n) : ℝ :=
  𝔼 x, mark (S x) * mark (view p.1 j x = p.2) * mark (x j = u)

def Heavy (S : Side s n → Prop) (θ : ℝ) (j : Fin s) (p : State s n) (u : Fin n) : Prop :=
  θ * mass S j p < joint S j p u

def Hit (S : Side s n → Prop) (θ : ℝ) (c : Bool) (j : Fin s) (x : Side s n) : Prop :=
  Heavy S θ j (node c j x) (x j)

def Light (S : Side s n → Prop) (θ : ℝ) (j : Fin s) (x : Side s n) : Prop :=
  S x ∧ ∀ c, ¬ Hit S θ c j x

theorem view_update {c : Bool} {i j : Fin s} (h : ¬ before c i j)
    (x : Side s n) (u : Fin n) : view c j (update x i u) = view c j x := by
  funext k
  unfold view
  by_cases hk : k = i
  · subst k; simp [h]
  · rw [update_of_ne hk]

variable {S : Side s n → Prop} {θ : ℝ} {j : Fin s} {p : State s n}

theorem mass_nonneg : 0 ≤ mass S j p :=
  expect_nonneg fun _ _ => mul_nonneg (mark_nonneg _) (mark_nonneg _)

theorem joint_nonneg {u : Fin n} : 0 ≤ joint S j p u :=
  expect_nonneg fun _ _ =>
    mul_nonneg (mul_nonneg (mark_nonneg _) (mark_nonneg _)) (mark_nonneg _)

theorem sum_mass (S : Side s n → Prop) (j : Fin s) : ∑ p, mass S j p = 2 * dens S := by
  rw [Fintype.sum_prod_type]
  simp only [mass, ← expect_sum_comm, ← mul_sum, sum_mark_eq, mul_one]
  simp_rw [Fintype.sum_bool, expect_add_distrib, two_mul]
  rfl

theorem sum_joint (S : Side s n → Prop) (j : Fin s) (p : State s n) :
    ∑ u, joint S j p u = mass S j p := by
  simp only [joint, mass, ← expect_sum_comm, ← mul_sum, sum_mark_eq, mul_one]

theorem joint_le_mass (u : Fin n) : joint S j p u ≤ mass S j p := by
  rw [← sum_joint]
  exact single_le_sum (f := joint S j p) (fun _ _ => joint_nonneg) (mem_univ u)

theorem joint_mono {T : Side s n → Prop} (h : ∀ x, S x → T x) (u : Fin n) :
    joint S j p u ≤ joint T j p u :=
  expect_le_expect (fun x _ => mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (mark_mono (h x)) (mark_nonneg _)) (mark_nonneg _))

/-- A conditional heavy list has at most `1/θ` entries, even at a zero-mass view. -/
theorem heavy_count (S : Side s n → Prop) (j : Fin s) (p : State s n)
    (θ : ℝ) :
    (∑ u, mark (Heavy S θ j p u)) * θ ≤ 1 := by
  by_cases hp : 0 < mass S j p
  · apply le_of_mul_le_mul_right _ hp
    rw [mul_assoc, one_mul, sum_mul]
    refine (sum_le_sum ?_).trans (sum_joint S j p).le
    intro u _
    by_cases hu : Heavy S θ j p u
    · rw [mark_of hu, one_mul]
      exact le_of_lt hu
    · rw [mark_not hu, zero_mul]
      exact joint_nonneg
  · have hm := le_antisymm (not_lt.mp hp) mass_nonneg
    have he (u : Fin n) : ¬ Heavy S θ j p u := by
      unfold Heavy
      rw [hm, mul_zero]
      exact not_lt.mpr ((joint_le_mass (j := j) (p := p) (S := S) u).trans hm.le)
    simp [he]

theorem joint_light (S : Side s n → Prop) (j : Fin s) (p : State s n)
    (u : Fin n) (hθ : 0 ≤ θ) :
    joint (Light S θ j) j p u ≤ θ * mass S j p := by
  by_cases hu : Heavy S θ j p u
  · have hz (x : Side s n) : mark (Light S θ j x) * mark (view p.1 j x = p.2) *
        mark (x j = u) = 0 := by
      by_cases hx : Light S θ j x
      · by_cases hv : view p.1 j x = p.2
        · by_cases hju : x j = u
          · have hnode : node p.1 j x = p := by simp [node, hv]
            exact (hx.2 p.1 (by rwa [Hit, hnode, hju])).elim
          · rw [mark_not hju, mul_zero]
        · rw [mark_not hv, mul_zero, zero_mul]
      · rw [mark_not hx, zero_mul, zero_mul]
    simp_rw [joint, hz]
    simpa only [Fintype.expect_const] using (mul_nonneg hθ (mass_nonneg (S := S) (j := j) (p := p)))
  · exact (joint_mono (fun _ h => h.1) u).trans (not_lt.mp hu)

end Ramsey.Matching
