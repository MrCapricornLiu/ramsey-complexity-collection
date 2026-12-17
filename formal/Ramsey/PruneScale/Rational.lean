module
public import Ramsey.PruneScale.Growth

/-! # A uniform rational threshold below two -/

@[expose] public section
noncomputable section
open Function Finset Filter
open scoped Classical BigOperators

namespace Ramsey.PruneScale
open Prune

variable {m L a b d : ℕ}

theorem degree_room (hb : 0 < b) (ha : a < 2*b) (hd : b*d*L ≤ a*m) :
    b*d*L + m ≤ 2*b*m ∧ d*L ≤ 2*m := by
  have hm := Nat.mul_le_mul_right m (show a+1 ≤ 2*b from ha)
  have h₁ : b*d*L + m ≤ 2*b*m := by nlinarith only [hd,hm]
  exact ⟨h₁,Nat.le_of_mul_le_mul_left (by nlinarith only [h₁]) hb⟩

theorem entropy_room (h : Ready m L) (hb : 0 < b) (ha : a < 2*b)
    (hd : b*d*L ≤ a*m) (hL : 40*b ≤ L) (hk : 8*b*(Nat.log 2 L+2) ≤ L) :
    entropy m L d + 261*(m/(2048*b)) ≤ 2*m := by
  obtain ⟨h₁,h₂⟩ := degree_room hb ha hd
  have h₃ : 4*b*d*(Nat.log 2 L+2) ≤ m := by
    nlinarith only [h₂,Nat.mul_le_mul_right d hk]
  have hm : L ≤ m := h.eq.le.trans (Nat.log_le_self _ _)
  have h₄ : 20*b*(m/L+1) ≤ m := by
    nlinarith only [hm,Nat.mul_div_le m L,Nat.mul_le_mul_right (m/L+1) hL]
  have h₅ : 1044*b*(m/(2048*b)) ≤ m :=
    (Nat.mul_le_mul_right _ (show 1044*b ≤ 2048*b by omega)).trans (Nat.mul_div_le _ _)
  unfold entropy
  refine (Nat.add_le_add_right (Nat.add_le_add_right
      (Nat.mul_le_mul_left d (bits_le _ h.eq)) _) _).trans ?_
  apply Nat.le_of_mul_le_mul_left _ hb
  nlinarith only [h₁,h₃,h₄,h₅]

/-- The explicit denominator is independent of a once a ≤ 2b - 1. -/
theorem rational_bound (hf : FiniteGoal) (hb : 0 < b) (ha : a < 2*b) :
    ∀ᶠ m : ℕ in atTop, ∀ d : ℕ, b*d*Nat.log 2 m ≤ a*m →
      failure m d (m/(2048*b)) ≤ (1/2:ℝ)^(m/(2048*b)) := by
  filter_upwards [eventually_ready,log_large (40*b),log_log_large (16+2*(8*b)+2)]
    with m hm hL hk
  intro d hd
  have ha' : 8*b*(Nat.log 2 (Nat.log 2 m)+2) ≤ Nat.log 2 m :=
    log_absorbed (by omega) hk
  exact hm.bound hf (hm.div_large hb (by omega)) (div_small _ hb)
    (entropy_room hm hb ha hd hL ha')

theorem threshold (hf : FiniteGoal) : Goal := by
  intro a b hb ha
  exact ⟨2048*b,by positivity,rational_bound hf hb ha⟩

end Ramsey.PruneScale
