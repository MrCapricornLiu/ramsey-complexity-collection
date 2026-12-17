module
public import Ramsey.Triangular.LoadGoal
public import Ramsey.Triangular.RankGoal

/-! # Simultaneous local certificates with few exposed pairs on regular sets -/

@[expose] public section
noncomputable section
open scoped Classical BigOperators
open Function Finset Filter
namespace Ramsey.Triangular

open Guards

def short (t k : ℕ) : Prop := (k:ℝ) ≤ 17000 * Real.sqrt t

structure Shield (t r n : ℕ) where
  expose : Labels (Fin n) t r → Finset (Site n)
  discard : Labels (Fin n) t r → Site n
  ok : Site n → Labels (Fin n) t r → Prop

/-- The quantity b is log₂ B in the paper. -/
structure Controlled {t r n : ℕ} (P : Shield t r n) (b : ℝ) : Prop where
  deletion : (𝔼 x, ((P.discard x).card : ℝ)) ≤ (n:ℝ) / (t:ℝ)^3
  many : ∀ (S : Site n) (x : Labels (Fin n) t r), S.card = t → regular x S →
    condAvg S x (fun y => mark (Disjoint S (P.discard y) ∧
       (t:ℝ)^2/4 < ((pairs S ∩ P.expose y).card:ℝ))) ≤ two (-12*(r:ℝ)*t)
  available : ∀ J x, short t J.card → Disjoint J (P.discard x) →
    ∀ e ∈ pairs J, e ∉ P.expose x → P.ok J x
  depends : ∀ J x y, (∀ i ∈ J, x i = y i) → P.ok J x → P.ok J y
  bound : ∀ S J x, S.card = t → J ⊆ S → 2 ≤ J.card → short t J.card →
    P.ok J x → condAvg J x (weight S) ≤ (n:ℝ)^(J.card-2) * two b * (t:ℝ)^(20*r*J.card)

def WitnessGoal : Prop :=
  ∀ D : ℝ, 0 < D → ∃ B : ℝ, 0 < B ∧ ∀ᶠ t : ℕ in atTop,
  RankBounds t D → ∀ r n : ℕ, 2 ≤ r → t ≤ n →
    two (49/100*(r:ℝ)*t) ≤ (n:ℝ) → ∀ b : ℝ, B*r*(bits t)^2 ≤ b →
    ∃ P : Shield t r n, Controlled P b

end Ramsey.Triangular
