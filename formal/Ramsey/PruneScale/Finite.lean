module
public import Ramsey.PruneScale.Polynomial

/-! # An explicit sufficient condition for the finite threshold -/

@[expose] public section
noncomputable section
open Function Finset Filter
open scoped Classical BigOperators

namespace Ramsey.PruneScale
open Prune

variable {m t L d : ℕ}

def bucket (m t : ℕ) := 2^(m-t)

def allowance (m t : ℕ) := 2^(2*m-260*t)

theorem bucket_space (hsm : 512*t ≤ m) (hpos : 6*m ≤ 2^t) :
    2*(3*m)*bucket m t ≤ 2^m := by
  calc
    _ ≤ 2^t * 2^(m-t) := Nat.mul_le_mul_right _ (by omega)
    _ = _ := by rw [← pow_add,show t+(m-t) = m by omega]

theorem bucket_scale (ht : 8 ≤ t) (hsm : 512*t ≤ m) (hpos : 6*m ≤ 2^t) :
    Scale (3*m) (bucket m t) t (allowance m t) := by
  refine ⟨ht,by omega,?_,?_⟩
  · apply Nat.pow_le_pow_right (by decide : 0 < 2)
    omega
  · rw [bucket,allowance,← pow_mul,← pow_add]
    exact Nat.pow_le_pow_right (by decide) (by omega)

theorem names_bound (ht : 8 ≤ t) (hsm : 512*t ≤ m) (hpos : 6*m ≤ 2^t) :
    (3*m) * bucket m t * (m+1) ≤ 2^(2*m-261*t) := by
  have hr : 3*m ≤ 2^t := by omega
  have hm : m+1 ≤ 2^t := by omega
  calc
    _ ≤ 2^t * 2^(m-t) * 2^t := Nat.mul_le_mul (Nat.mul_le_mul_right _ hr) hm
    _ ≤ _ := by
      rw [← pow_add,← pow_add]
      exact Nat.pow_le_pow_right (by decide) (by omega)

theorem enough (hL : 0 < L) (ht : 8 ≤ t) (hsm : 512*t ≤ m)
    (hpos : 6*m ≤ 2^t) (hc : entropy m L d + 261*t ≤ 2*m) :
    Enough m d (bucket m t) t (allowance m t) := by
  refine ⟨bucket_space hsm hpos,?_,bucket_scale ht hsm hpos⟩
  have hp : monomials m d ≤ 2^(2*m-261*t) :=
    (monomials_bound (by omega : 0 < m) hL d).trans (Nat.pow_le_pow_right (by decide) (by omega))
  refine (Nat.add_le_add hp (names_bound ht hsm hpos)).trans ?_
  rw [← mul_two,← pow_succ,allowance]
  exact Nat.pow_le_pow_right (by decide) (by omega)

theorem finite_bound (h : FiniteGoal) (hL : 0 < L) (ht : 8 ≤ t) (hsm : 512*t ≤ m)
    (hpos : 6*m ≤ 2^t) (hc : entropy m L d + 261*t ≤ 2*m) :
    failure m d t ≤ (1/2:ℝ)^t := by
  let : NeZero (bucket m t) := ⟨by unfold bucket; positivity⟩
  exact h _ _ _ _ _ (enough hL ht hsm hpos hc)

end Ramsey.PruneScale
