module
public import Ramsey.UniformMatrix.WeightedGoal

/-! # Exceptional columns and weighted absolute bounds from large rectangles -/

@[expose] public section
noncomputable section
open Finset
open scoped Classical BigOperators
namespace Ramsey.UniformMatrix

variable {X : Type} {L ρ k D : ℝ}

def Rectangular (W : X → X → ℝ) (L ρ : ℝ) : Prop :=
  ∀ B C : Finset X, L ≤ (B.card : ℝ) → L ≤ (C.card : ℝ) →
    |𝔼 x ∈ B, 𝔼 y ∈ C, (W x y - 1)| ≤ ρ

theorem Rectangular.swap {W : X → X → ℝ} (h : Rectangular W L ρ) :
    Rectangular (fun x y => W y x) L ρ := by
  intro B C hB hC
  rw [expect_comm]
  exact h C B hC hB

private theorem nonempty_of_large {B : Finset X} (hL : 0 < L) (hB : L ≤ (B.card : ℝ)) :
    B.Nonempty :=
  card_pos.mp (by exact_mod_cast hL.trans_le hB)

variable [Fintype X] {p f : X → ℝ}

/-- No integration is needed. The sets of strict positive and strict negative
deviations each violate the mean bound if they reach size L. -/
theorem exceptional (hL : 0 < L) (f : X → ℝ)
    (h : ∀ B : Finset X, L ≤ (B.card : ℝ) → |𝔼 x ∈ B, f x| ≤ ρ) :
    (#{x | ρ < |f x|} : ℝ) ≤ 2*L := by
  have one (g : X → ℝ) (hg : ∀ B : Finset X, L ≤ (B.card : ℝ) → (𝔼 x ∈ B, g x) ≤ ρ) :
      (#{x | ρ < g x} : ℝ) ≤ L := by
    let B : Finset X := {x | ρ < g x}
    by_contra! hB
    obtain ⟨i, hi⟩ := nonempty_of_large (B := B) hL hB.le
    have hs (x) (hx : x ∈ B) : ρ < g x := (mem_filter.mp hx).2
    exact (hg B hB.le).not_gt (lt_expect (fun x hx => (hs x hx).le) ⟨i, hi, hs i hi⟩)
  have hp := one f (fun B hB => (abs_le'.mp (h B hB)).1)
  have hn := one (fun x => -f x) (by
    intro B hB
    rw [expect_neg_distrib]
    exact (abs_le'.mp (h B hB)).2)
  have eq : ({x | ρ < |f x|} : Finset X) = ({x | ρ < f x} : Finset X) ∪ ({x | ρ < -f x} : Finset X) := by
    ext x
    simp [lt_abs]
  rw [eq, two_mul]
  exact le_trans (by exact_mod_cast card_union_le _ _) (add_le_add hp hn)

theorem Dist.mean_abs (hp : Dist p k) (f : X → ℝ) {A : ℝ} (h : ∀ x, |f x| ≤ A) :
    |∑ x, p x * f x| ≤ A := by
  calc
    _ ≤ ∑ x, |p x * f x| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ x, p x * A := by
      refine sum_le_sum fun x _ => ?_
      rw [abs_mul, abs_of_nonneg (hp.nonneg x)]
      exact mul_le_mul_of_nonneg_left (h x) (hp.nonneg x)
    _ = _ := by rw [← sum_mul, hp.mass, one_mul]

theorem Dist.charge (hp : Dist p k) (hk : 0 ≤ k) (hρ : 0 ≤ ρ)
    (g : X → ℝ) (hg : ∀ x, |g x| ≤ 1) (he : (#{x | ρ < |g x|} : ℝ) ≤ D) :
    (∑ x, p x * |g x|) ≤ ρ + D*k := by
  calc
    _ ≤ ∑ x, (p x * ρ + if ρ < |g x| then k else 0) := by
      refine sum_le_sum fun x _ => ?_
      by_cases hx : ρ < |g x|
      · rw [ite_eq_left hx]
        have ht := mul_le_mul_of_nonneg_left (hg x) (hp.nonneg x)
        rw [mul_one] at ht
        exact (ht.trans (hp.atom x)).trans (le_add_of_nonneg_left (mul_nonneg (hp.nonneg x) hρ))
      · rw [ite_eq_right hx, add_zero]
        exact mul_le_mul_of_nonneg_left (not_lt.mp hx) (hp.nonneg x)
    _ ≤ _ := by
      rw [sum_add_distrib, ← sum_mul, hp.mass, one_mul, ← sum_filter, sum_const, nsmul_eq_mul]
      exact add_le_add le_rfl (mul_le_mul_of_nonneg_right he hk)

theorem Dist.mean_test (hp : Dist p k) (hL : 0 < L) (hk : 0 ≤ k) (hρ : 0 ≤ ρ)
    (hf : ∀ x, |f x| ≤ 1) (g : X → ℝ) (hg : ∀ x, |g x| ≤ 1)
    (h : ∀ B : Finset X, L ≤ (B.card : ℝ) → |𝔼 x ∈ B, g x| ≤ ρ) :
    |∑ x, p x * f x * g x| ≤ ρ + 2*L*k := by
  refine (abs_sum_le_sum_abs _ _).trans (le_trans ?_
    (hp.charge hk hρ g hg (exceptional hL g h)))
  refine sum_le_sum fun x _ => ?_
  rw [abs_mul, abs_mul, abs_of_nonneg (hp.nonneg x)]
  exact mul_le_mul_of_nonneg_right
    ((mul_le_mul_of_nonneg_left (hf x) (hp.nonneg x)).trans_eq (mul_one _)) (abs_nonneg _)

theorem Rectangular.cut {W : X → X → ℝ} (h : Rectangular W L ρ)
    (hw : ∀ x y, |W x y - 1| ≤ 1) (hL : 0 < L) (hρ : 0 ≤ ρ) (hk : 0 ≤ k) :
    Cut W k (ρ + 2*L*k) (2*L) := by
  intro p hp f hf
  have ht (C : Finset X) (hC : L ≤ (C.card : ℝ)) :
      |𝔼 y ∈ C, deviation W p f y| ≤ ρ + 2*L*k := by
    have hn := nonempty_of_large hL hC
    unfold deviation
    rw [expect_sum_comm]
    simp_rw [← mul_expect]
    refine hp.mean_test hL hk hρ hf (fun x => 𝔼 y ∈ C, (W x y - 1)) ?_
      (fun B hB => h B C hB hC)
    intro x
    exact abs_le.mpr ⟨le_expect hn fun y _ => (abs_le.mp (hw x y)).1,
      expect_le hn fun y _ => (abs_le.mp (hw x y)).2⟩
  have he := exceptional hL _ ht
  refine ⟨he, fun q hq => hq.charge hk (by positivity) _ ?_ he⟩
  intro y
  simp only [deviation, mul_assoc]
  apply hp.mean_abs
  intro x
  rw [abs_mul]
  exact (mul_le_mul_of_nonneg_right (hf x) (abs_nonneg _)).trans (by simpa using hw x y)

theorem Rectangular.both {W : X → X → ℝ} (h : Rectangular W L ρ)
    (hw : ∀ x y, |W x y - 1| ≤ 1) (hL : 0 < L) (hρ : 0 ≤ ρ) : BothCuts W L ρ := by
  intro k hk
  exact ⟨h.cut hw hL hρ hk, h.swap.cut (fun x y => hw y x) hL hρ hk⟩

end Ramsey.UniformMatrix
