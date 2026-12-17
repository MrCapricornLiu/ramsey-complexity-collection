module
public import Ramsey.CellDag.Demand

/-! # Bounded differences for a function of selected independent bits -/

@[expose] public section
noncomputable section
open scoped Classical BigOperators
open Function Finset Filter
namespace Ramsey.CellDag

section Bits

variable {I : Type}

/-- Toggle one coordinate, preserving the uniform distribution. -/
def toggle (i : I) : Equiv.Perm (I → Bool) where
  toFun x j := if j = i then !(x j) else x j
  invFun x j := if j = i then !(x j) else x j
  left_inv x := by funext j; by_cases e : j = i <;> simp [e]
  right_inv x := by funext j; by_cases e : j = i <;> simp [e]

theorem toggle_apply (i j : I) (x : I → Bool) :
    toggle i x j = if j = i then !(x j) else x j := rfl

def smooth (i : I) (f : (I → Bool) → ℝ) (x : I → Bool) :=
  (f x + f (toggle i x)) * (1/2)

def Uses (S : Finset I) (f : (I → Bool) → ℝ) : Prop :=
  ∀ x y, (∀ i ∈ S, x i = y i) → f x = f y

def Changes (f : (I → Bool) → ℝ) : Prop :=
  ∀ i x, |f x - f (toggle i x)| ≤ 2

theorem Uses.smooth {S : Finset I} {f : (I → Bool) → ℝ} {i : I}
    (h : Uses (insert i S) f) : Uses S (CellDag.smooth i f) := by
  intro x y hxy
  unfold CellDag.smooth
  by_cases e : x i = y i
  · have h₁ (j) (hj : j ∈ insert i S) : x j = y j := by
      rcases mem_insert.mp hj with rfl|hj
      exact e
      exact hxy _ hj
    rw [h _ _ h₁,h (toggle i x) (toggle i y) (by
      intro j hj; rw [toggle_apply,toggle_apply,h₁ _ hj])]
  · have h₁ : x i = !(y i) := by cases hx : x i <;> cases hy : y i <;> simp_all
    rw [h x (toggle i y) (by
      intro j hj
      rw [toggle_apply]
      split_ifs with ej
      · subst j; exact h₁
      exact hxy _ (mem_of_mem_insert_of_ne hj ej)),
      h (toggle i x) y (by
      intro j hj
      rw [toggle_apply]
      split_ifs with ej
      · subst j; simp [h₁]
      exact hxy _ (mem_of_mem_insert_of_ne hj ej)),add_comm]

theorem Changes.smooth {f : (I → Bool) → ℝ} (h : Changes f) (i : I) :
    Changes (CellDag.smooth i f) := by
  intro j x
  have e : toggle i (toggle j x) = toggle j (toggle i x) := by
    funext k
    simp only [toggle_apply]
    split_ifs <;> rfl
  rw [CellDag.smooth,CellDag.smooth,e,abs_le]
  rcases abs_le.mp (h j x) with ⟨a,b⟩
  rcases abs_le.mp (h j (toggle i x)) with ⟨c,d⟩
  constructor <;> linarith

theorem pair_exp {a b : ℝ} (h : |a-b| ≤ 2) (t : ℝ) :
    (Real.exp (t*a)+Real.exp (t*b))*(1/2) ≤
    Real.exp (t^2) * Real.exp (t*((a+b)*(1/2))) := by
  let y := t*((a+b)*(1/2))
  let x := t*((a-b)*(1/2))
  have hsq : ((a-b)*(1/2))^2 ≤ 1 := by nlinarith [abs_le.mp h |>.1, abs_le.mp h |>.2]
  have hx : Real.cosh x ≤ Real.exp (t^2) := by
    refine (Real.cosh_le_exp_half_sq _).trans (Real.exp_le_exp.mpr ?_)
    dsimp [x]
    rw [mul_pow]
    nlinarith [mul_le_mul_of_nonneg_left hsq (sq_nonneg t)]
  refine le_trans (b:=Real.cosh x * Real.exp y) ?_
    (mul_le_mul_of_nonneg_right hx (Real.exp_pos _).le)
  rw [Real.cosh_eq,div_mul_eq_mul_div,add_mul _ _ (Real.exp y),← Real.exp_add,← Real.exp_add,
    show x+y=t*a by dsimp [x,y];ring,show -x+y=t*b by dsimp [x,y];ring]
  exact le_of_eq (by ring)

variable [Fintype I]

theorem smooth_mean (i : I) (f : (I → Bool) → ℝ) :
    (𝔼 x, smooth i f x) = 𝔼 x, f x := by
  simp only [smooth,← expect_mul,expect_add_distrib]
  rw [Fintype.expect_equiv (toggle i) (fun x => f (toggle i x)) f (fun _ => rfl)]
  ring

theorem mgf (S : Finset I) (f : (I → Bool) → ℝ) (h : Uses S f) (c : Changes f) (t : ℝ) :
    (𝔼 x, Real.exp (t*f x)) ≤ Real.exp (S.card*t^2+t*(𝔼 x, f x)) := by
  induction S using Finset.induction_on generalizing f with
  | empty =>
    have e : f = fun _ => f (fun _ => false) :=
      funext fun x => h _ _ (by simp)
    rw [e]
    simp
  | @insert i S hi ih =>
    rw [← smooth_mean i (fun x => Real.exp (t*f x))]
    refine le_trans (b:=𝔼 x, Real.exp (t^2) * Real.exp (t*smooth i f x)) ?_ ?_
    · exact expect_le_expect fun x _ => pair_exp (c i x) t
    rw [← mul_expect]
    refine (mul_le_mul_of_nonneg_left (ih _ h.smooth (c.smooth i)) (Real.exp_pos _).le).trans ?_
    rw [← Real.exp_add,smooth_mean,card_insert_of_notMem hi,Nat.cast_add,Nat.cast_one]
    exact le_of_eq (by congr 1; ring)

end Bits

end Ramsey.CellDag
