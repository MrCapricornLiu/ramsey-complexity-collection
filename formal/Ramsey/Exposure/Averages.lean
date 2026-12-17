module
public import Ramsey.Triangular.WitnessGoal
public import Ramsey.Guards.Count

/-! # Conditional averages and independent resampling -/

@[expose] public section
noncomputable section
open scoped Classical BigOperators
open Function Finset Filter Module Submodule
namespace Ramsey.Exposure
open Triangular Guards

variable {I E V : Type} {A C : Finset I} {x y : I → E} {i : I}

theorem pinned (hi : i ∈ A) : pin A x y i = x i := by
  simp [pin,hi]

theorem fresh (hi : i ∉ A) : pin A x y i = y i := by
  simp [pin,hi]

theorem agree_pin (h : ∀ i ∈ A, x i = y i) (z : I → E) : pin A x z = pin A y z := by
  funext i
  by_cases hi : i ∈ A
  · rw [pinned hi,pinned hi,h i hi]
  rw [fresh hi,fresh hi]

section
variable [Fintype I] [Fintype E]

theorem avg_nonneg (A : Finset I) (x : I → E) {f : (I → E) → ℝ} (hf : ∀ z, 0 ≤ f z) :
    0 ≤ condAvg A x f := expect_nonneg fun _ _ => hf _

theorem avg_mono (A : Finset I) (x : I → E) {f g : (I → E) → ℝ}
    (h : ∀ z, f z ≤ g z) : condAvg A x f ≤ condAvg A x g :=
  expect_le_expect fun _ _ => h _

theorem avg_sum {α : Type} (A : Finset I) (x : I → E) (T : Finset α)
    (f : α → (I → E) → ℝ) :
    condAvg A x (fun z => ∑ a ∈ T, f a z) = ∑ a ∈ T, condAvg A x (f a) :=
  expect_sum_comm _ _ _

theorem avg_left (A : Finset I) (x : I → E) (c : ℝ) (f : (I → E) → ℝ) :
    condAvg A x (fun z => c * f z) = c * condAvg A x f :=
  (mul_expect _ _ _).symm

theorem avg_empty (x : I → E) (f : (I → E) → ℝ) : condAvg ∅ x f = 𝔼 z, f z := by
  apply expect_congr rfl
  intro z _
  congr 1

variable [Nonempty E]

theorem mix (A : Finset I) (f : (I → E) → ℝ) :
    (𝔼 x : I → E, condAvg A x f) = 𝔼 x, f x := by
  let exchange (p : (I → E) × (I → E)) := (pin A p.1 p.2, pin A p.2 p.1)
  have inv : Involutive exchange := by
    rintro ⟨x,y⟩
    ext i <;> by_cases hi : i ∈ A <;> simp [exchange,pin,hi]
  have h := Fintype.expect_equiv inv.toPerm
    (fun p => f (pin A p.1 p.2)) (fun p => f p.1) (fun _ => rfl)
  simp only [← univ_product_univ, expect_product, Fintype.expect_const] at h
  exact h

theorem tower (h : A ⊆ C) (x : I → E) (f : (I → E) → ℝ) :
    condAvg A x (fun z => condAvg C z f) = condAvg A x f := by
  apply Eq.trans _ (mix C (fun y => f (pin A x y)))
  unfold condAvg
  apply expect_congr rfl
  intro y _
  apply expect_congr rfl
  intro z _
  congr 1
  funext i
  by_cases ha : i ∈ A
  · rw [pinned (h ha),pinned ha,pinned ha]
  rw [fresh ha (x:=x) (y:=pin C y z)]
  by_cases hc : i ∈ C
  · rw [pinned hc,pinned hc,fresh ha]
  rw [fresh hc,fresh hc]

theorem avg_const (A : Finset I) (x : I → E) (c : ℝ) : condAvg A x (fun _ => c) = c :=
  Fintype.expect_const _

theorem avg_limit (A : Finset I) (x : I → E) {f : (I → E) → ℝ} {c : ℝ}
    (h : ∀ z, f z ≤ c) : condAvg A x f ≤ c :=
  (avg_mono A x (g:=fun _ => c) h).trans_eq (avg_const A x c)

theorem step_cond (h : A ⊆ C) (x : I → E) (P : (I → E) → Prop)
    (dep : ∀ z w, (∀ i ∈ C, z i = w i) → (P z ↔ P w))
    (f : (I → E) → ℝ) :
    condAvg A x (fun z => mark (P z) * f z) =
      condAvg A x (fun z => mark (P z) * condAvg C z f) := by
  rw [← tower h x (fun z => mark (P z) * f z)]
  refine expect_congr rfl fun z _ => ?_
  change condAvg C _ _ = _ * condAvg C _ _
  rw [← avg_left]
  refine expect_congr rfl fun w _ => ?_
  dsimp only
  rw [← dep (pin A x z) (pin C (pin A x z) w) (fun _ hi => (pinned hi).symm)]

theorem tensor [DecidableEq I] (a : I → E) (f : (I → E) → ℝ) (c : I → ℝ)
    (hc : ∀ i, 0 ≤ c i)
    (step : ∀ i y, y i = a i → f y ≤ c i * (𝔼 b, f (update y i b))) :
    f a ≤ (∏ i, c i) * (𝔼 b, f b) := by
  have aux (S : Finset I) : f a ≤ (∏ i ∈ S, c i) * (𝔼 b, f (pin S b a)) := by
    induction S using Finset.induction_on with
    | empty =>
      have he (b : I → E) : pin ∅ b a = a := funext fun _ => fresh (notMem_empty _)
      simp [he]
    | insert i S hi ih =>
      rw [prod_insert hi,mul_comm (c i),mul_assoc]
      refine ih.trans (mul_le_mul_of_nonneg_left ?_ (prod_nonneg fun _ _ => hc _))
      rw [avg_update i (fun b => f (pin (insert i S) b a)),mul_expect]
      apply expect_le_expect
      intro y _
      have eq (b : E) : pin (insert i S) (update y i b) a = update (pin S y a) i b := by
        funext j
        by_cases e : j = i
        · subst j
          simp [pin]
        simp [pin,e]
      simp_rw [eq]
      exact step i _ (fresh hi)
  have he (b : I → E) : pin univ b a = b := funext fun _ => pinned (mem_univ _)
  simpa only [he] using aux univ

end

end Ramsey.Exposure
