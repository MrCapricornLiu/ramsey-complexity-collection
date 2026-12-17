module
public import Ramsey.Signed.Goal

/-! # Even moments by coordinate sign changes -/

@[expose] public section
noncomputable section
open Finset Filter Function
open scoped Classical BigOperators
open Ramsey.Guards (mark mark_of mark_not mark_nonneg mark_and mark_mono mark_union
  mark_all mark_sum avg_product avg_update)
namespace Ramsey.Signed

section
variable {Ω I : Type} [Fintype Ω] [Fintype I]

def Toggles (f : Ω → I → ℝ) : Prop :=
  (∀ ω i, |f ω i| = 1) ∧
  ∀ i, ∃ e : Equiv.Perm Ω, (∀ ω, f (e ω) i = -f ω i) ∧
    (∀ ω j, j ≠ i → f (e ω) j = f ω j)

theorem abs_even (x : ℝ) (m : ℕ) : |x|^(2*m) = x^(2*m) := by
  rw [pow_mul, sq_abs, ← pow_mul]

theorem even_nonneg (x : ℝ) (m : ℕ) : 0 ≤ x^(2*m) := by
  rw [← abs_even]
  positivity

theorem max_even (x y : ℝ) (m : ℕ) :
    max |x| |y| ^ (2*m) ≤ x^(2*m) + y^(2*m) := by
  rcases le_total |x| |y| with h|h
  · rw [max_eq_right h,abs_even]; exact le_add_of_nonneg_left (even_nonneg _ _)
  · rw [max_eq_left h,abs_even]; exact le_add_of_nonneg_right (even_nonneg _ _)

theorem toggle_bound (x y z : ℝ) (m : ℕ) (hz : |z| = 1) (he : x-y = 2*z) :
    z*x^(2*m+1) + (-z)*y^(2*m+1) ≤
      2 * (2*(m:ℝ)+1) * (x^(2*m)+y^(2*m)) := by
  rw [neg_mul, ← sub_eq_add_neg, ← mul_sub]
  apply le_trans (le_abs_self _)
  rw [abs_mul, hz, one_mul]
  refine (abs_pow_sub_pow_le (a := x) (b := y) (n := 2*m+1)).trans ?_
  rw [he, abs_mul, hz, mul_one, abs_of_pos (by norm_num : (0:ℝ)<2), Nat.add_sub_cancel]
  push_cast
  exact mul_le_mul_of_nonneg_left (max_even x y m) (by positivity)

theorem toggle_term {f : Ω → I → ℝ} (hf : Toggles f) (i : I) (m : ℕ) :
    (𝔼 ω, f ω i * (∑ j, f ω j)^(2*m+1)) ≤
      (4*((m:ℝ)+1)) * 𝔼 ω, (∑ j, f ω j)^(2*m) := by
  obtain ⟨e,he,hj⟩ := hf.2 i
  let S (ω : Ω) := ∑ j, f ω j
  have hd (ω : Ω) : S ω - S (e ω) = 2*f ω i := by
    unfold S
    rw [← sum_sub_distrib, Fintype.sum_eq_single i]
    · rw [he]; ring
    · intro j hji
      rw [hj ω j hji, sub_self]
  have hp (ω : Ω) : f ω i * (S ω)^(2*m+1) + f (e ω) i * (S (e ω))^(2*m+1) ≤
      2 * (2*(m:ℝ)+1) * ((S ω)^(2*m)+(S (e ω))^(2*m)) := by
    rw [he]
    exact toggle_bound _ _ _ m (hf.1 ω i) (hd ω)
  have ha := expect_le_expect (s := univ) (fun ω _ => hp ω)
  rw [expect_add_distrib, ← mul_expect, expect_add_distrib] at ha
  have ha₁ := Fintype.expect_equiv e
    (fun ω => f (e ω) i * (S (e ω))^(2*m+1))
    (fun ω => f ω i * (S ω)^(2*m+1)) (fun _ => rfl)
  have ha₂ := Fintype.expect_equiv e (fun ω => (S (e ω))^(2*m))
    (fun ω => (S ω)^(2*m)) (fun _ => rfl)
  rw [ha₁, ha₂] at ha
  have hn : 0 ≤ 𝔼 ω, (S ω)^(2*m) := expect_nonneg fun _ _ => even_nonneg _ _
  change (𝔼 ω, f ω i * (S ω)^(2*m+1)) ≤ (4*((m:ℝ)+1)) * 𝔼 ω, (S ω)^(2*m)
  linarith

end

section
variable {Ω I : Type} [Fintype Ω] [Fintype I]

theorem sum_moment {f : Ω → I → ℝ} [Nonempty Ω] (hf : Toggles f) (m : ℕ) :
    (𝔼 ω, (∑ j, f ω j)^(2*m)) ≤ (4*(m:ℝ)*Fintype.card I)^m := by
  induction m with
  | zero => simp
  | succ m ih =>
    have hS (ω : Ω) : (∑ j, f ω j)^(2*(m+1)) =
        ∑ i, f ω i * (∑ j, f ω j)^(2*m+1) := by
      rw [← sum_mul, show 2*(m+1) = 2*m+1+1 by omega, pow_succ', mul_comm]
    simp_rw [hS]
    rw [expect_sum_comm]
    refine (sum_le_sum fun i _ => toggle_term hf i m).trans ?_
    rw [sum_const, card_univ, nsmul_eq_mul, ← mul_assoc]
    refine (mul_le_mul_of_nonneg_left ih (by positivity)).trans ?_
    push_cast
    rw [pow_succ']
    apply mul_le_mul
    · apply le_of_eq; ring
    · apply pow_le_pow_left₀ (by positivity)
      gcongr
      linarith
    · positivity
    · positivity

theorem avg_moment [Nonempty Ω] [Nonempty I] {f : Ω → I → ℝ} (hf : Toggles f) (m : ℕ) :
    (𝔼 ω, (𝔼 j, f ω j)^(2*m)) ≤ (4*(m:ℝ)/Fintype.card I)^m := by
  let N : ℝ := Fintype.card I
  have hn : 0 < N := by unfold N; positivity
  have hs (ω : Ω) : (𝔼 j, f ω j)^(2*m) =
      (∑ j, f ω j)^(2*m) * (N^(2*m))⁻¹ := by
    rw [Fintype.expect_eq_sum_div_card, div_pow, div_eq_mul_inv]
  simp_rw [hs]
  rw [← expect_mul, ← div_eq_mul_inv]
  refine (div_le_div_of_nonneg_right (sum_moment hf m) (by positivity)).trans ?_
  change (4*(m:ℝ)*N)^m / N^(2*m) ≤ (4*(m:ℝ)/N)^m
  rw [div_pow, mul_pow, pow_mul N 2 m, pow_two N, mul_pow N N m]
  exact le_of_eq (by field_simp)

theorem even_markov (f : Ω → ℝ) (m : ℕ) (c : ℝ) (hc : 0 ≤ c) :
    (𝔼 ω, mark (c < |f ω|)) * c^(2*m) ≤ 𝔼 ω, (f ω)^(2*m) := by
  rw [expect_mul]
  refine expect_le_expect fun ω _ => ?_
  by_cases he : c < |f ω|
  · rw [mark_of he, one_mul, ← abs_even (f ω)]
    exact pow_le_pow_left₀ hc he.le _
  · rw [mark_not he,zero_mul]
    exact even_nonneg _ _

end

section
def phase (b : Bool) : ℝ := if b then -1 else 1

def spin (b : Bool) : ℝ := if b then 1 else -1

@[simp] theorem abs_phase (b : Bool) : |phase b| = 1 := by cases b <;> norm_num [phase]
@[simp] theorem abs_spin (b : Bool) : |spin b| = 1 := by cases b <;> norm_num [spin]
@[simp] theorem phase_flip (b : Bool) : phase (!b) = -phase b := by cases b <;> norm_num [phase]
@[simp] theorem spin_flip (b : Bool) : spin (!b) = -spin b := by cases b <;> norm_num [spin]

theorem phase_xor (a b : Bool) : phase (a ^^ b) = phase a * phase b := by
  cases a <;> cases b <;> norm_num [phase]
theorem spin_xor (a b : Bool) : spin (a ^^ b) = spin a * phase b := by
  cases a <;> cases b <;> norm_num [spin,phase]

variable {I : Type} [DecidableEq I]

def bitFlip (i : I) : Equiv.Perm (I → Bool) :=
  Involutive.toPerm (fun x => update x i (!(x i))) (by
    intro x
    simp)

@[simp] theorem flip_same (i : I) (x : I → Bool) : bitFlip i x i = !(x i) := by
  change (update x i (!(x i))) i = _
  simp

theorem flip_ne (i : I) (x : I → Bool) {j : I} (h : j ≠ i) :
    bitFlip i x j = x j := by
  change (update x i (!(x i))) j = _
  rw [update_of_ne h]

theorem phase_toggle (I : Type) [DecidableEq I] :
    Toggles (fun x : I → Bool => fun i => phase (x i)) := by
  refine ⟨fun _ _ => abs_phase _, fun i => ⟨bitFlip i, ?_, ?_⟩⟩
  · intro x; simp
  · intro x j h; simp only [flip_ne i x h]

end


end Ramsey.Signed
