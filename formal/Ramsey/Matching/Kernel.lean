module
public import Ramsey.Signed.MatchGoal
public import Ramsey.Signed.Scale

/-! # A dyadic bound for a reversible signed kernel -/

@[expose] public section
noncomputable section
open Finset Filter Function
open scoped Classical BigOperators
open Ramsey.Guards (mark mark_of mark_not mark_nonneg mark_and mark_mono mark_union
  mark_all mark_sum avg_product avg_update)
open Ramsey.Signed

namespace Ramsey.Matching

variable {X I : Type} [Fintype X] [Fintype I]

/-- Each edge carries a label, and all edges of a fixed label get the same sign. -/
def op (B : X → I → X → ℝ) (b : I → Bool) (f : X → ℝ) (x : X) : ℝ :=
  ∑ u, ∑ y, B x u y * spin (b u) * f y

def form (π f g : X → ℝ) : ℝ := ∑ x, π x * f x * g x

/-- The entries of the powers of the signed kernel. -/
def walk (B : X → I → X → ℝ) (b : I → Bool) (m : ℕ) (x z : X) : ℝ :=
  (op B b)^[m] (fun y => mark (y = z)) x

/-- A single simultaneous failure event, including weights chosen after seeing the signs. -/
def Fails (π : X → ℝ) (B : X → I → X → ℝ) (δ : ℝ) (b : I → Bool) : Prop :=
  ∃ f : X → ℝ, (∀ x, |f x| ≤ 1) ∧ δ < |form π f (op B b f)|

/-- A reversible substochastic kernel with each label carrying at most θ per row. -/
structure Kernel (π : X → ℝ) (B : X → I → X → ℝ) (θ : ℝ) : Prop where
  pos : ∀ x, 0 ≤ π x
  mass : ∑ x, π x = 1
  nonneg : ∀ x u y, 0 ≤ B x u y
  row : ∀ x, ∑ u, ∑ y, B x u y ≤ 1
  label : ∀ x u, ∑ y, B x u y ≤ θ
  balance : ∀ x u y, π x * B x u y = π y * B y u x

variable {π : X → ℝ} {B : X → I → X → ℝ} {θ : ℝ} (b : I → Bool)

theorem walk_zero (x z : X) : walk B b 0 x z = mark (x = z) := rfl

theorem walk_succ (m : ℕ) (x z : X) :
    walk B b (m+1) x z = ∑ u, ∑ y, B x u y * spin (b u) * walk B b m y z := by
  unfold walk
  rw [iterate_succ_apply']
  rfl

theorem walk_apply (f : X → ℝ) (m : ℕ) (x : X) :
    (op B b)^[m] f x = ∑ z, walk B b m x z * f z := by
  induction m generalizing x with
  | zero =>
    rw [Fintype.sum_eq_single x]
    · rw [walk_zero, mark_of rfl, one_mul]
      rfl
    · intro z hz
      rw [walk_zero, mark_not (Ne.symm hz), zero_mul]
  | succ m ih =>
    rw [iterate_succ_apply']
    simp_rw [op, ih, walk_succ, mul_sum, sum_mul]
    rw [sum_comm (s := (univ : Finset X)) (t := (univ : Finset I))]
    refine sum_congr rfl fun u _ => ?_
    rw [sum_comm]
    simp_rw [mul_assoc]

theorem Kernel.adjoint (h : Kernel π B θ) (f g : X → ℝ) :
    form π (op B b f) g = form π f (op B b g) := by
  simp only [form, op, mul_sum, sum_mul]
  rw [sum_comm, sum_comm (s := (univ : Finset X)) (t := (univ : Finset I))]
  refine sum_congr rfl fun u _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => ?_
  linear_combination (spin (b u) * f x * g y) * h.balance y u x

theorem Kernel.adjoint_iterate (h : Kernel π B θ) (f g : X → ℝ) (m : ℕ) :
    form π ((op B b)^[m] f) g = form π f ((op B b)^[m] g) := by
  induction m generalizing g with
  | zero => rfl
  | succ m ih =>
    rw [iterate_succ_apply', h.adjoint, ih, iterate_succ_apply]

theorem Kernel.cauchy (h : Kernel π B θ) {f : X → ℝ}
    (hf : ∀ x, |f x| ≤ 1) (g : X → ℝ) :
    (form π f g)^2 ≤ form π g g := by
  let c := form π f g
  have h₁ (x : X) : 2*c*(π x * f x * g x) ≤ π x * c^2 + π x * g x * g x := by
    have hf' : (f x)^2 ≤ 1 := by simpa using pow_le_pow_left₀ (abs_nonneg _) (hf x) 2
    have hx : 2*c*(f x*g x) ≤ c^2 + (g x)^2 := by
      nlinarith only [sq_nonneg (c * f x - g x), mul_le_mul_of_nonneg_left hf' (sq_nonneg c)]
    have := h.pos x
    linear_combination π x * hx
  have h₂ := sum_le_sum (s := univ) fun x _ => h₁ x
  rw [← mul_sum, sum_add_distrib, ← sum_mul, h.mass] at h₂
  change 2*c*c ≤ 1*c^2 + form π g g at h₂
  change c^2 ≤ _
  linarith

/-- Dyadic powers from Cauchy–Schwarz. No eigenvalue choice is required. -/
theorem Kernel.dyadic (h : Kernel π B θ) {f : X → ℝ} (hf : ∀ x, |f x| ≤ 1) (p : ℕ) :
    |form π f (op B b f)|^(2^p) ≤ |form π f ((op B b)^[2^p] f)| := by
  induction p with
  | zero => simp
  | succ p ih =>
    rw [pow_succ, pow_mul, Nat.mul_two, iterate_add_apply, ← h.adjoint_iterate]
    refine (pow_le_pow_left₀ (by positivity) ih 2).trans ?_
    rw [sq_abs]
    exact (h.cauchy hf _).trans (le_abs_self _)

theorem Kernel.form_bound (h : Kernel π B θ) {f g : X → ℝ} {a : ℝ}
    (hf : ∀ x, |f x| ≤ 1) (hg : ∀ x, |g x| ≤ a) :
    |form π f g| ≤ a := by
  refine (abs_sum_le_sum_abs _ _).trans ?_
  have hb (x : X) : |π x * f x * g x| ≤ π x * a := by
    rw [abs_mul, abs_mul, abs_of_nonneg (h.pos x)]
    simpa only [mul_one] using mul_le_mul
      (mul_le_mul_of_nonneg_left (hf x) (h.pos x)) (hg x)
      (abs_nonneg _) (by simpa only [mul_one] using h.pos x)
  refine (sum_le_sum fun x _ => hb x).trans ?_
  rw [← sum_mul, h.mass, one_mul]

theorem Kernel.witness (h : Kernel π B θ) {p : ℕ} {v δ : ℝ}
    (hδ : 0 ≤ δ) (hsize : Fintype.card X * v ≤ δ^(2^p)) (hbad : Fails π B δ b) :
    ∃ w : X × X, v < |walk B b (2^p) w.1 w.2| := by
  obtain ⟨f,hf,hf'⟩ := hbad
  by_contra! hw
  refine hf'.not_ge (le_of_pow_le_pow_left₀ (by positivity : (2:ℕ)^p ≠ 0) hδ
    ((h.dyadic b hf p).trans ((h.form_bound hf ?_).trans hsize)))
  intro x
  rw [walk_apply]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  have hb (z : X) : |walk B b (2^p) x z * f z| ≤ v := by
    rw [abs_mul]
    exact (mul_le_of_le_one_right (abs_nonneg _) (hf z)).trans (hw (x,z))
  refine (sum_le_sum fun z _ => hb z).trans ?_
  rw [sum_const, card_univ, nsmul_eq_mul]

theorem Kernel.bounded (h : Kernel π B θ) {f : X → ℝ} (hf : ∀ x, |f x| ≤ 1) :
    |form π f (op B b f)| ≤ 1 := by
  apply h.form_bound hf
  intro x
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum ?_).trans (h.row x))
  intro u _
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun y _ => ?_)
  rw [abs_mul, abs_mul, abs_spin, mul_one, abs_of_nonneg (h.nonneg x u y)]
  exact mul_le_of_le_one_right (h.nonneg _ _ _) (hf y)

end Ramsey.Matching
