module
public import Ramsey.AdaptiveCode.CompressionGoal

/-! # Rank vectors of a fixed list of matrices over arbitrary fields -/
@[expose] public section
noncomputable section
open MvPolynomial
open scoped Classical BigOperators
namespace Ramsey.AdaptiveCode

/-- Every entry is zero, one, or a single scalar parameter. -/
def RankEntry {σ : Type} (p : MvPolynomial σ ℤ) : Prop :=
  p = 0 ∨ p = 1 ∨ ∃ i, p = X i

/-- Specialize all matrices using the same field and tuple of parameter values. -/
def rankPattern {σ κ ι J : Type} [Fintype J]
    (M : κ → Matrix ι J (MvPolynomial σ ℤ)) (F : Type) [Field F] (x : σ → F) : κ → ℕ :=
  fun k => ((M k).map (eval₂ (Int.castRingHom F) x)).rank

/-- The cover counts the rank vectors over all choices of fields and points together. -/
def RankGoal : Prop :=
  ∀ {σ κ ι J : Type} [Fintype σ] [Fintype κ] [Fintype ι] [Fintype J]
    (M : κ → Matrix ι J (MvPolynomial σ ℤ)) (_ : ∀ k i j, RankEntry (M k i j)),
    ∃ C : Finset (κ → ℕ),
      (∀ (F : Type) [Field F] (x : σ → F), rankPattern M F x ∈ C) ∧
      Nat.clog 2 C.card ≤ 2 * (2 + Fintype.card σ *
        Nat.clog 2 (Fintype.card κ * Fintype.card ι + 1) +
        Nat.clog 2 (Nat.clog 2 ((Fintype.card ι).factorial ^ Fintype.card κ)))

end Ramsey.AdaptiveCode
