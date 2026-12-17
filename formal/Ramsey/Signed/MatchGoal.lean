module
public import Ramsey.Signed.Toggle

/-! # The uniform matching estimate and the exact dimension question -/

@[expose] public section
noncomputable section
open Finset Filter Function
open scoped Classical BigOperators
open Ramsey.Guards (mark mark_of mark_not mark_nonneg mark_and mark_mono mark_union
  mark_all mark_sum avg_product avg_update)
namespace Ramsey.Signed

abbrev MatchBits (s n : ℕ) := Fin s → Fin n → Fin n → Bool

def stepSize (n : ℕ) : ℝ := 1 / (2:ℝ)^(32*(Nat.log 2 n / 4096))

/-- A bound simultaneous over all bounded weights, including arbitrary
off-diagonal tables. The two large weights can inspect either entire side. -/
def Matched {s n : ℕ} (R : MatchBits s n) : Prop :=
  ∀ (g h : Side s n → ℝ) (f : Fin s → Fin s → Fin n → Fin n → ℝ),
    (∀ x, |g x| ≤ 1) → (∀ y, |h y| ≤ 1) →
    (∀ i j, i ≠ j → ∀ x y, |f i j x y| ≤ 1) →
    |𝔼 x : Side s n, 𝔼 y : Side s n, (g x * h y *
      ∏ j, ∏ i, if i = j then spin (R j (x j) (y j)) else f i j (x i) (y j))|
    ≤ stepSize n ^ s

def MatchGoal : Prop :=
  ∀ᶠ n : ℕ in atTop, ∀ s : ℕ, 1 ≤ s → 2^(4096*s) ≤ n →
    (𝔼 R : MatchBits s n, mark (¬ Matched R)) ≤ 1 / (n : ℝ)^(4*s)

def Exact {r n : ℕ} (G : SimpleGraph (Vertex r n)) : Prop :=
  ∀ d T, Tests G d T → r*r ≤ d

def ExactGoal : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop, ∀ r : ℕ, 1 ≤ r → 2^(4096*r) ≤ n →
    (𝔼 ω : Bits r n, mark (¬ Exact (graph ω))) < ε


end Ramsey.Signed
