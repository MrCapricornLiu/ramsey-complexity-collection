module
public import Ramsey.Bounds

/-! # A finite parameter range for row lists and simultaneous regularity -/
@[expose] public section
noncomputable section
namespace Ramsey.AdaptiveCode

structure Room (m k r : ℕ) : Prop where
  r_ge : 16 ≤ r
  m_ge : 4096*r ≤ m
  k_sq : k ≤ r^2
  k_pow : k ≤ 2^r

/-- The numerical assumptions for sampling row lists inside ordered pools. -/
abbrev RoomCost (m k r : ℕ) : Prop :=
  ∀ {ℓ e s E : ℕ}, ℓ ≤ 2^(1024*r) → e ≤ 2^(m-4096*r) →
    s ≤ 2^(1024*r^2) → E ≤ 2^(2*m-4096*r+1) →
    let a : ℕ := 2^(m-r)
    let t := 16*r
    0 < a ∧ ℓ ≤ a ∧ k*a ≤ 2^m ∧
      (E:ℝ) * ((k:ℝ)*ℓ/a)^2 + (s:ℝ) * 2^k * ((ℓ:ℝ)*e/a)^t < 1

/-- The number of labels, row generators, and parameters used in the trials,
and the single-trial error required for a uniform scheme. -/
abbrev SchemeFit (k r : ℕ) : Prop :=
  let B : ℕ := 2^(704*r)
  let X : ℕ := 2^(256*r)
  let J := 2*X
  let ℓ := k*B*J
  let I := k*2^r+1
  let D : ℕ := 2^(248*r)
  let L : ℕ := 2^(64*r)
  let N := X^k
  ℓ ≤ 2^(1024*r) ∧ k*ℓ ≤ 2^(1024*r) ∧ k*ℓ*2^r ≤ 2^(1026*r) ∧
    (I+1)*I*D ≤ X ∧ 1 ≤ D ∧ D ≤ X ∧ I ≤ L ∧ 1 ≤ L ∧
    totalErr k (32*r) D (L:ℝ) (N:ℝ) ≤ 1/4

def RoomGoal : Prop :=
  ∀ m k r : ℕ, Room m k r → RoomCost m k r ∧ SchemeFit k r

end Ramsey.AdaptiveCode
