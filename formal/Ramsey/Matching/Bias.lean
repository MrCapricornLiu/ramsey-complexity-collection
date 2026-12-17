module
public import Ramsey.Matching.Channel
public import Ramsey.Matching.Encoding

/-! # Single-column responses and their prefix–suffix factorization -/

@[expose] public section
noncomputable section
open Finset Filter Function
open scoped Classical BigOperators
open Ramsey.Guards (mark mark_of mark_not mark_nonneg mark_and mark_mono mark_union
  mark_all mark_sum avg_product avg_update)
open Ramsey.Signed

namespace Ramsey.Matching

variable {s n κ : ℕ}

abbrev Panel (n : ℕ) := Fin n → Fin n → Bool
abbrev Table (s n : ℕ) := Fin s → Fin n → Fin n → ℝ

def Admissible (j : Fin s) (f : Table s n) : Prop :=
  ∀ i, i ≠ j → ∀ u z, |f i u z| ≤ 1

def cross (j : Fin s) (R : Panel n) (f : Table s n) (x : Side s n) (z : Fin n) : ℝ :=
  ∏ i, if i = j then spin (R (x j) z) else f i (x i) z

def bias (j : Fin s) (R : Panel n) (h : Fin n → ℝ) (f : Table s n) (x : Side s n) : ℝ :=
  𝔼 z, h z * cross j R f x z

def part (c : Bool) (j : Fin s) (f : Table s n) (x : Side s n) (z : Fin n) : ℝ :=
  ∏ i, if before c i j then f i (x i) z else 1

def stateTest (j : Fin s) (h : Fin n → ℝ) (f : Table s n)
    (z : Fin n) (p : State s n) : ℝ :=
  (if p.1 then 1 else h z) * part p.1 j f p.2 z

def column (R : Panel n) (z u : Fin n) : Bool := R u z

variable {j : Fin s} {h : Fin n → ℝ} {f : Table s n}

theorem mul_bounded {a b : ℝ} (ha : |a| ≤ 1) (hb : |b| ≤ 1) : |a*b| ≤ 1 := by
  rw [abs_mul]
  exact (mul_le_of_le_one_right (abs_nonneg _) hb).trans ha

theorem cross_bound (R : Panel n) (hf : Admissible j f) (x : Side s n) (z : Fin n) :
    |cross j R f x z| ≤ 1 := by
  refine prod_bounded ?_ _
  intro i
  split_ifs with hi
  · exact (abs_spin _).le
  · exact hf i hi _ _

theorem bias_bound [NeZero n] (R : Panel n) (hh : ∀ z, |h z| ≤ 1)
    (hf : Admissible j f) (x : Side s n) : |bias j R h f x| ≤ 1 :=
  avg_bounded (fun z => mul_bounded (hh z) (cross_bound R hf x z))

theorem part_bound (c : Bool) (hf : Admissible j f) (x : Side s n) (z : Fin n) :
    |part c j f x z| ≤ 1 := by
  refine prod_bounded ?_ _
  intro i
  split_ifs with hi
  · exact hf i (by intro he; subst i; cases c <;> simp [before] at hi) _ _
  · simp

theorem test_bound (hh : ∀ z, |h z| ≤ 1) (hf : Admissible j f)
    (z : Fin n) (p : State s n) : |stateTest j h f z p| ≤ 1 := by
  apply mul_bounded _ (part_bound _ hf _ _)
  split_ifs
  · simp
  · exact hh z

theorem bias_scale (j : Fin s) (R : Panel n) (h : Fin n → ℝ) (f : Table s n)
    (x : Side s n) (c : ℝ) :
    bias j R (fun z => c * h z) f x = c * bias j R h f x := by
  simp only [bias, mul_expect, mul_assoc]

theorem encode_bias [NeZero n] (a : Scale s n κ) (R : Panel n)
    (hh : ∀ z, |h z| ≤ 1) (hf : Admissible j f) :
    ∃ C : Block s n κ, ∀ x, 4 * |score C x - bias j R h f x| ≤ tiny κ 160 := by
  let F (z : Fin n) (i : Fin s) (u : Fin n) :=
    if i = j then h z * spin (R u z) else f i u z
  have hF (z : Fin n) (i : Fin s) (u : Fin n) : |F z i u| ≤ 1 := by
    unfold F
    split_ifs with he
    · exact mul_bounded (hh z) (abs_spin _).le
    · exact hf i he u z
  have he (x : Side s n) (z : Fin n) : (∏ i, F z i (x i)) = h z * cross j R f x z := by
    have h₁ : h z = ∏ i, if i = j then h z else 1 :=
      (Fintype.prod_ite_eq' j (fun _ => h z)).symm
    unfold cross
    rw [h₁, ← prod_mul_distrib]
    refine prod_congr rfl fun i _ => ?_
    by_cases hi : i = j
    · simp [F, hi]
    · simp [F, hi]
  obtain ⟨C,hC⟩ := encode a F hF
  refine ⟨C, fun x => ?_⟩
  simpa only [he, bias] using hC x

theorem cross_parts (j : Fin s) (R : Panel n) (f : Table s n) (x : Side s n)
    (z : Fin n) :
    cross j R f x z = spin (R (x j) z) * part false j f x z * part true j f x z := by
  have h₁ : spin (R (x j) z) = ∏ i, if i = j then spin (R (x j) z) else 1 :=
    (Fintype.prod_ite_eq' j (fun _ => spin (R (x j) z))).symm
  unfold cross part
  conv_rhs => rw [h₁, ← prod_mul_distrib, ← prod_mul_distrib]
  refine prod_congr rfl fun i _ => ?_
  rcases lt_trichotomy i j with hi | hi | hi
  · simp [before, hi, hi.ne, not_lt.mpr hi.le]
  · simp [before, hi]
  · simp [before, hi, hi.ne', not_lt.mpr hi.le]

variable [NeZero n]

theorem part_view (c : Bool) (j : Fin s) (f : Table s n) (x : Side s n) (z : Fin n) :
    part c j f (view c j x) z = part c j f x z := by
  refine prod_congr rfl fun i _ => ?_
  by_cases hi : before c i j <;> simp [view, hi]

theorem cross_test (j : Fin s) (R : Panel n) (h : Fin n → ℝ) (f : Table s n)
    (x : Side s n) (z : Fin n) :
    spin (column R z (x j)) * stateTest j h f z (node false j x) *
      stateTest j h f z (node true j x) = h z * cross j R f x z := by
  simp only [stateTest, node, Bool.false_eq_true, ↓reduceIte, part_view, column, cross_parts]
  ring

def atColumn (S : Side s n → Prop) (θ : ℝ) (j : Fin s) (R : Panel n)
    (h : Fin n → ℝ) (f : Table s n) (z : Fin n) : ℝ :=
  form (weight S j) (stateTest j h f z)
    (op (trans S θ j) (column R z) (stateTest j h f z))

theorem avg_column {S : Side s n → Prop} (hS : 0 < dens S) (θ : ℝ) (j : Fin s)
    (R : Panel n) (h : Fin n → ℝ) (f : Table s n) :
    dens S * (𝔼 z, atColumn S θ j R h f z) =
      𝔼 x, mark (Light S θ j x) * bias j R h f x := by
  simp_rw [atColumn, mul_expect, channel_form hS, cross_test, bias, mul_expect]
  rw [expect_comm]

end Ramsey.Matching
