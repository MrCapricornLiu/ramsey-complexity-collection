module
public import Ramsey.CoreMix.FrameGoal
public import Ramsey.CoreMix.BalanceGoal
public import Ramsey.ReserveJanson.ThinGoal
public import Ramsey.CorePartition.StableGoal

/-! # The uniform numerical requirements at three times the logarithm -/

@[expose] public section
noncomputable section
open scoped Classical BigOperators
open Function Finset Filter
namespace Ramsey.CoreMix

open CoreCost CoreFlow UniformMatrix CoreLocal CorePartition
open ReserveJanson (bucketSize fullSize cutoff localFloor largeError Exceptional)
variable {m q L M : ℕ}

/-- Deterministic interface after fixing m, the group bound and the alphabet.
The number of letters per label is allowed to vary between positions. -/
structure Regime (m q L M : ℕ) (f : Front) (d a : ℝ) : Prop where
  positive : 0 < m ∧ 0 < q ∧ 0 < L
  cap : M ≤ 3*m
  valid : f.Valid (3*m)
  usable : 1/(q:ℝ) ≤ f.b.short.atom
  room : CutRoom f.b (2^m) a
  loss : 9 * f.b.init ≤ d
  rows : 9 * f.b.ν ≤ d
  threshold : f.b.z = (1-d)*m
  space : 8 * (m:ℝ)^2 * (L:ℝ)^(M^2) * f.floor ≤ q
  combined : 8 * (m:ℝ)^2 * f.minimum ≤ q
  ample : 1 ≤ f.floor

structure Specs (d : ℝ) where
  a : ℝ
  ν : ℝ
  τ : ℝ
  γ : ℝ
  good : 0 < a ∧ 0 < ν ∧ 0 < τ ∧ 2*a+τ < 1/3 ∧ 0 < γ
  choose : ∀ M : ℕ, ∃ (ζ : ℝ) (L : ℕ → ℕ) (f : ℕ → Front), 0 < ζ ∧ ζ < 1 ∧
    ∀ᶠ m : ℕ in atTop, (2:ℝ)^(ζ*m) ≤ L m ∧
      Regime m (bucketSize m) (L m) M (f m) d a ∧
      (f m).b.ν = ν ∧ (f m).b.s = cutoff m τ ∧ (f m).minimum = fullSize m 48 3 ∧
      (f m).floor = localFloor m a ∧ (f m).b.T = largeError m γ

def ScaleGoal : Prop := ∀ d : ℝ, 0 < d → d ≤ 1/4 → Nonempty (Specs d)

def Typical {V : Type} (m L : ℕ) (f : Front) (a : ℝ) (G : BitsGraph V) :=
  (∀ c, Weighted G c (2^m) a) ∧
  ¬ ReserveJanson.Obstruction (3*m) (bucketSize m) L f.b.s f.minimum f.floor f.b.T (edge G)

def AvailablePartition (m q M : ℕ) (ν : ℝ) :=
  ∀ {A : Table (Fin (3*m)) (Fin q)} {p : Fin (3*m) → Fin q → ℝ},
    Template A → ProductLaw p →
    (∀ i v, 1/(q:ℝ)/2 ≤ p i v ∧ p i v ≤ 2*(1/(q:ℝ))) → ∀ d : Fin (3*m) → ℝ,
    ∃ (G : Type) (_ : Fintype G) (g : Fin (3*m) → G) (E : G → G → Prop)
      (D : Fin (3*m) → Fin (3*m) → ℝ) (T : Fin (3*m) → Finset (Fin q)),
      (∀ i, q ≤ 2*m^2 * (T i).card) ∧
      Prepared ν M A (inputCost p A) (flat T) g E D ∧ Stable ν p A d D

def TypicalGoal : Prop :=
  ∀ d : ℝ, 0 < d → d ≤ 1/4 → ∀ ε : ℝ, 0 < ε → ∀ᶠ m : ℕ in atTop,
    ∃ (L M : ℕ) (f : Front) (a : ℝ), Regime m (bucketSize m) L M f d a ∧
      AvailablePartition m (bucketSize m) M f.b.ν ∧
      ∀ (V : Type) [Fintype V] [DecidableEq V], Fintype.card V = 2^m →
        (𝔼 G : BitsGraph V, flag (¬ Typical m L f a G)) ≤ ε

end Ramsey.CoreMix
