module
public import Ramsey.Threshold.Challenge

/-! # Basic identities for product measures on finite cubes -/

@[expose] public section
noncomputable section
open scoped Classical BigOperators
open Finset Function Module Submodule
namespace Ramsey.Channel
open Threshold

variable {I : Type} [Fintype I] {p : ℝ}

theorem nonnegative (hp : p ∈ Set.Icc (0:ℝ) 1) (x : I → Bool) :
    0 ≤ weight p x := by
  refine prod_nonneg fun i _ => ?_
  unfold mass
  split
  · exact hp.1
  exact sub_nonneg.mpr hp.2

theorem positive (hp : p ∈ Set.Ioo (0:ℝ) 1) (x : I → Bool) :
    0 < weight p x := by
  refine prod_pos fun i _ => ?_
  unfold mass
  split
  · exact hp.1
  exact sub_pos.mpr hp.2

theorem total (I : Type) [Fintype I] (p : ℝ) : ∑ x : I → Bool, weight p x = 1 := by
  have e : ∑ b : Bool, mass p b = 1 := by
    rw [Fintype.sum_bool]; simp [mass]
  rw [show ∑ x : I → Bool, weight p x = ∏ _i : I, ∑ b : Bool, mass p b from
    (Fintype.prod_sum (κ:=fun _ : I => Bool) fun _ => mass p).symm]
  simp only [e,prod_const_one]

theorem constant (I : Type) [Fintype I] (p a : ℝ) :
    avg p (fun _ : I → Bool => a) = a := by
  rw [avg,← sum_mul,total,one_mul]

theorem ordered (hp : p ∈ Set.Icc (0:ℝ) 1) {f g : (I → Bool) → ℝ}
    (h : ∀ x, f x ≤ g x) : avg p f ≤ avg p g :=
  sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (h x) (nonnegative hp x)

theorem prob_bounds (hp : p ∈ Set.Icc (0:ℝ) 1) (f : (I → Bool) → Bool) :
    prob p f ∈ Set.Icc (0:ℝ) 1 := by
  constructor
  · rw [← constant I p 0]
    apply ordered hp
    intro x
    cases f x <;> simp [bit]
  rw [← constant I p 1]
  apply ordered hp
  intro x
  cases f x <;> simp [bit]

theorem avg_sum {J : Type} [Fintype J] (p : ℝ) (f : J → (I → Bool) → ℝ) :
    avg p (fun x => ∑ j, f j x) = ∑ j, avg p (f j) := by
  simp only [avg,mul_sum]
  exact sum_comm

theorem avg_sub (p : ℝ) (f g : (I → Bool) → ℝ) :
    avg p (fun x => f x - g x) = avg p f - avg p g := by
  simp only [avg,mul_sub,sum_sub_distrib]

theorem avg_mul (p a : ℝ) (f : (I → Bool) → ℝ) :
    avg p (fun x => a * f x) = a * avg p f := by
  unfold avg
  rw [mul_sum]
  exact sum_congr rfl fun _ _ => mul_left_comm _ _ _

theorem avg_end (b : Bool) (f : (I → Bool) → ℝ) :
    avg (bit b) f = f (fun _ => b) := by
  have hw (x : I → Bool) : weight (bit b) x = if x = fun _ => b then 1 else 0 := by
    split
    · subst x
      cases b <;> simp [weight,bit,mass]
    rename_i hn
    obtain ⟨i,hi⟩ := Function.ne_iff.mp hn
    apply prod_eq_zero (mem_univ i)
    cases b <;> cases h : x i <;> simp_all [mass,bit]
  simp [avg,hw]

theorem bit_mono : Monotone bit := by
  intro a b hab
  cases a <;> cases b <;> simp_all [bit]
  exact False.elim ((by decide : ¬true ≤ false) hab)

variable [DecidableEq I]

def toggle (i : I) : Equiv.Perm (I → Bool) :=
  Involutive.toPerm (fun x : I → Bool => update x i (!x i))
    (by intro x; simp [update_idem])

theorem paired (i : I) {f g : (I → Bool) → ℝ}
    (h : ∀ x, f x + f (toggle i x) = g x + g (toggle i x)) :
    ∑ x, f x = ∑ x, g x := by
  have he := sum_congr (s₁:=univ) rfl (fun x _ => h x)
  rw [sum_add_distrib,sum_add_distrib,Equiv.sum_comp (toggle i) f,Equiv.sum_comp (toggle i) g] at he
  linarith

def rest (p : ℝ) (i : I) (x : I → Bool) : ℝ :=
  ∏ j ∈ univ.erase i, mass p (x j)

theorem weight_eq (p : ℝ) (i : I) (x : I → Bool) :
    weight p x = rest p i x * mass p (x i) :=
  (prod_erase_mul _ _ (mem_univ i)).symm

theorem rest_toggle (p : ℝ) (i : I) (x : I → Bool) :
    rest p i (toggle i x) = rest p i x := by
  apply prod_congr rfl
  intro j hj
  exact congrArg (mass p) (update_of_ne (mem_erase.mp hj).1 _ _)

omit [Fintype I] in
theorem update_le (x : I → Bool) (i : I) (a : Bool) (ha : a ≤ x i) :
    update x i a ≤ x := by
  intro j
  by_cases h : j = i
  · simpa [h] using ha
  simp [h]

omit [Fintype I] in
theorem le_update (x : I → Bool) (i : I) (a : Bool) (ha : x i ≤ a) :
    x ≤ update x i a := by
  intro j
  by_cases h : j = i
  · simpa [h] using ha
  simp [h]

end Ramsey.Channel
