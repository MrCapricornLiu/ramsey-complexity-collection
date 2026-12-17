module
public import Ramsey.UniformMatrix.WeightedGoal

/-! # One-step prediction from two signed cut tests -/

@[expose] public section
noncomputable section
open Finset
open scoped Classical BigOperators
namespace Ramsey.UniformMatrix

variable {X : Type} [Fintype X] {W : X → X → ℝ} {p f : X → ℝ} {k η D A : ℝ}

omit [Fintype X] in
theorem normalize_test (ha : 0 ≤ A) (hf : ∀ x, |f x| ≤ A) :
    ∃ g : X → ℝ, (∀ x, |g x| ≤ 1) ∧ ∀ x, f x = A*g x := by
  rcases ha.eq_or_lt with h | h
  · subst A
    exact ⟨fun _ => 0, by simp, fun x => by simpa using hf x⟩
  · refine ⟨fun x => f x / A, fun x => ?_, fun x => ?_⟩
    · rw [abs_div, abs_of_pos h, div_le_iff₀ h, one_mul]
      exact hf x
    · field_simp

theorem normal_sub_one (hp : Dist p k) (W : X → X → ℝ) (y : X) :
    normal W p y - 1 = deviation W p (fun _ => 1) y := by
  simp [deviation, normal, mul_sub, sum_sub_distrib, hp.mass]

theorem normal_nonneg (hw : ∀ x y, 0 ≤ W x y) (hp : Dist p k) (y : X) :
    0 ≤ normal W p y := sum_nonneg (fun x _ => mul_nonneg (hp.nonneg x) (hw x y))

private theorem factor_predict (hw : ∀ x y, 0 ≤ W x y) (hp : Dist p k) (ha : 0 ≤ A)
    (hf : ∀ x, |f x| ≤ A) (y : X) :
    |predict (update W p y) f| ≤ A ∧
      normal W p y * predict (update W p y) f = ∑ x, p x * W x y * f x := by
  let z := normal W p y
  let s := ∑ x, p x * W x y * f x
  have eq : predict (update W p y) f = s / z := by
    simp only [predict, update, s, z, div_mul_eq_mul_div, sum_div]
  have hs : |s| ≤ z * A := by
    have hq (x : X) : 0 ≤ p x * W x y := mul_nonneg (hp.nonneg x) (hw x y)
    unfold s z normal
    rw [sum_mul]
    refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun x _ => ?_)
    rw [abs_mul, abs_of_nonneg (hq x)]
    exact mul_le_mul_of_nonneg_left (hf x) (hq x)
  rw [eq]
  rcases (normal_nonneg hw hp y).eq_or_lt with h | h
  · have hz : z = 0 := h.symm
    have hs' : s = 0 := by simpa [hz] using hs
    change |s/z| ≤ A ∧ z*(s/z) = s
    simpa [hs'] using ha
  · have hz : 0 < z := h
    change |s/z| ≤ A ∧ z*(s/z) = s
    rw [abs_div, abs_of_pos hz, div_le_iff₀ hz, mul_comm A]
    exact ⟨hs, by field_simp⟩

theorem change_bound (hw : ∀ x y, 0 ≤ W x y) (hp : Dist p k) (ha : 0 ≤ A)
    (hf : ∀ x, |f x| ≤ A) {g : X → ℝ} (he : ∀ x, f x = A*g x) (y : X) :
    |change W p f y| ≤ A * (|deviation W p g y| + |deviation W p (fun _ => 1) y|) := by
  obtain ⟨hb, hz⟩ := factor_predict hw hp ha hf y
  have eq : A * deviation W p g y =
      normal W p y * predict (update W p y) f - predict p f := by
    rw [hz]
    unfold predict deviation
    rw [mul_sum, ← sum_sub_distrib]
    refine sum_congr rfl fun x _ => ?_
    rw [he x]
    ring
  have diff : change W p f y = A * deviation W p g y -
      predict (update W p y) f * deviation W p (fun _ => 1) y := by
    rw [eq, ← normal_sub_one hp]
    unfold change
    ring
  rw [diff, mul_add]
  refine (abs_sub _ _).trans ?_
  rw [abs_mul, abs_of_nonneg ha, abs_mul]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_right hb (abs_nonneg _))

theorem prediction : PredictionGoal := by
  intro X _ W k η D A hw hc ha p hp f hf
  obtain ⟨g, hg, he⟩ := normalize_test ha hf
  obtain ⟨eg, ag⟩ := hc p hp g hg
  obtain ⟨e1, a1⟩ := hc p hp (fun _ => 1) (by simp)
  have hb := change_bound hw hp ha hf he
  constructor
  · let S : Finset X := {y | η < |deviation W p g y|}
    let T : Finset X := {y | η < |deviation W p (fun _ => 1) y|}
    have hs : ({y | 2*A*η < |change W p f y|} : Finset X) ⊆ S ∪ T := by
      intro y hy
      by_contra h
      simp only [S, T, mem_union, mem_filter, mem_univ, true_and, not_or, not_lt] at h
      have hu := (hb y).trans (mul_le_mul_of_nonneg_left (add_le_add h.1 h.2) ha)
      exact (mem_filter.mp hy).2.not_ge (hu.trans_eq (by ring))
    rw [two_mul D]
    have hcard := (card_le_card hs).trans (card_union_le S T)
    exact le_trans (by exact_mod_cast hcard) (add_le_add eg e1)
  · intro q hq
    calc
      _ ≤ ∑ y, q y * (A * (|deviation W p g y| + |deviation W p (fun _ => 1) y|)) :=
        sum_le_sum fun y _ => mul_le_mul_of_nonneg_left (hb y) (hq.nonneg y)
      _ = A * ((∑ y, q y * |deviation W p g y|) +
          (∑ y, q y * |deviation W p (fun _ => 1) y|)) := by
        rw [← sum_add_distrib, mul_sum]
        exact sum_congr rfl fun y _ => by ring
      _ ≤ A * ((η+D*k)+(η+D*k)) := mul_le_mul_of_nonneg_left
        (add_le_add (ag q hq) (a1 q hq)) ha
      _ = _ := by ring

end Ramsey.UniformMatrix
