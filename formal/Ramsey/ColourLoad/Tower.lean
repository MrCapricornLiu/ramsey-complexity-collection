module
public import Ramsey.Triangular.LoadGoal

/-! # Conditional finite means and coordinate resampling -/

@[expose] public section
noncomputable section
open Finset Filter Function
open scoped Classical BigOperators
open Ramsey.Guards Ramsey.Triangular
namespace Ramsey.ColourLoad

section
variable {I V : Type}

def Reads (D : Finset I) (f : (I → V) → ℝ) : Prop :=
  ∀ x y, (∀ i ∈ D, x i = y i) → f x = f y

theorem Reads.enlarge {A D : Finset I} {f : (I → V) → ℝ}
    (h : Reads A f) (hs : A ⊆ D) : Reads D f :=
  fun x y he => h x y (fun _ hi => he _ (hs hi))

theorem Reads.pin_eq {D : Finset I} {f : (I → V) → ℝ}
    (h : Reads D f) (x y : I → V) : f (pin D x y) = f x :=
  h _ _ (fun i hi => by simp [pin,hi])

theorem pin_nest {A D : Finset I} (h : A ⊆ D) (x y z : I → V) :
    pin A x (pin D y z) = pin D (pin A x y) z := by
  ext i
  by_cases hi : i ∈ A
  · simp [pin,hi,h hi]
  · by_cases hd : i ∈ D <;> simp [pin,hi,hd]

variable [Fintype I] [Fintype V] [DecidableEq I]

theorem cond_eq (D : Finset I) (x : I → V) (f : (I → V) → ℝ) :
    condAvg D x f = 𝔼 y, f (pin D x y) := by
  unfold condAvg
  exact expect_congr (by ext; simp) (fun _ _ => rfl)

theorem avg_cond [Nonempty V] (D : Finset I) (f : (I → V) → ℝ) :
    (𝔼 x, f x) = 𝔼 x, condAvg D x f := by
  let swap : (I → V) × (I → V) → (I → V) × (I → V) :=
    fun p => (pin D p.1 p.2,pin D p.2 p.1)
  have hi : Involutive swap := by
    rintro ⟨x,y⟩
    ext i <;> by_cases h : i ∈ D <;> simp [swap,pin,h]
  have he := Fintype.expect_equiv hi.toPerm (fun p => f (pin D p.1 p.2))
    (fun p => f p.1) (fun _ => rfl)
  simp only [← univ_product_univ,expect_product,Fintype.expect_const] at he
  simp only [cond_eq]
  exact he.symm

end

section
variable {I V : Type} [Fintype I] [Fintype V] {D A : Finset I}

theorem cond_mono {f g : (I → V) → ℝ} (h : ∀ x, f x ≤ g x) (x : I → V) :
    condAvg D x f ≤ condAvg D x g :=
  expect_le_expect fun _ _ => h _

theorem cond_nonneg {f : (I → V) → ℝ} (h : ∀ x, 0 ≤ f x) (x : I → V) :
    0 ≤ condAvg D x f :=
  expect_nonneg fun _ _ => h _

theorem cond_sum {J : Type} (s : Finset J) (x : I → V) (f : J → (I → V) → ℝ) :
    condAvg D x (fun y => ∑ j ∈ s, f j y) = ∑ j ∈ s, condAvg D x (f j) := by
  unfold condAvg
  rw [expect_sum_comm]

theorem cond_mul (x : I → V) (f : (I → V) → ℝ) (a : ℝ) :
    condAvg D x (fun y => f y * a) = condAvg D x f * a := by
  unfold condAvg
  rw [expect_mul]

theorem mul_cond (x : I → V) (a : ℝ) (f : (I → V) → ℝ) :
    condAvg D x (fun y => a * f y) = a * condAvg D x f := by
  unfold condAvg
  rw [mul_expect]

theorem cond_inter {f : (I → V) → ℝ} (hf : Reads A f) (D : Finset I) (x : I → V) :
    condAvg D x f = condAvg (A ∩ D) x f := by
  refine expect_congr rfl fun y _ => hf _ _ ?_
  intro i hi
  by_cases h : i ∈ D <;> simp [pin,hi,h]

variable [Nonempty V]

theorem cond_tower (h : A ⊆ D) (x : I → V) (f : (I → V) → ℝ) :
    condAvg A x f = condAvg A x (fun y => condAvg D y f) := by
  unfold condAvg
  rw [avg_cond D]
  simp only [condAvg,pin_nest h]

theorem local_tower (h : A ⊆ D) (x : I → V) {f : (I → V) → ℝ}
    (hf : Reads D f) (g : (I → V) → ℝ) :
    condAvg A x (fun y => f y * g y) = condAvg A x (fun y => f y * condAvg D y g) := by
  rw [cond_tower h]
  simp only [condAvg,hf.pin_eq,← mul_expect]

theorem local_tower_le (h : A ⊆ D) (x : I → V) {f g : (I → V) → ℝ} {c : ℝ}
    (hf : Reads D f) (hf₀ : ∀ y, 0 ≤ f y) (hg : ∀ y, condAvg D y g ≤ c) :
    condAvg A x (fun y => f y * g y) ≤ condAvg A x f * c := by
  rw [local_tower h x hf,← cond_mul]
  exact cond_mono (fun y => mul_le_mul_of_nonneg_left (hg _) (hf₀ _)) _

end

section
variable {I V : Type} [Fintype I] [Fintype V] [DecidableEq I] [Nonempty V]

theorem avg_separate {D : Finset I} {f g : (I → V) → ℝ}
    (hf : Reads D f) (hg : ∀ x y, g (pin D x y) = g y) :
    (𝔼 x, f x * g x) = (𝔼 x, f x) * 𝔼 x, g x := by
  rw [avg_cond D]
  simp only [cond_eq,hf.pin_eq,hg,← mul_expect,← expect_mul]

theorem mean_le_of_cond {D : Finset I} {f : (I → V) → ℝ} {c : ℝ}
    (h : ∀ x, condAvg D x f ≤ c) :
    (𝔼 x, f x) ≤ c := by
  rw [avg_cond D]
  exact expect_le univ_nonempty (fun x _ => h x)

omit [Nonempty V] in
theorem cond_empty (x : I → V) (f : (I → V) → ℝ) :
    condAvg ∅ x f = 𝔼 y, f y := by
  rw [cond_eq]
  exact expect_congr rfl fun _ _ => congrArg f (by ext; simp [pin])

end



end Ramsey.ColourLoad
