module
public import Ramsey.CoreCost.TangentGoal

/-! # Elimination of a prescribed subtuple with capped updates -/

@[expose] public section
noncomputable section
open scoped Classical BigOperators
open Function Finset Filter
namespace Ramsey.CoreCost

variable {I V : Type}

abbrev Table (I V : Type) := I → I → V → V → ℝ

def sample (B : Table I V) (x : I → V) : I → I → ℝ :=
  fun i j => B i j (x i) (x j)

def capped (q : I → V → ℝ) (W : Table I V) (m : ℝ)
    (x : I → V) (U : Finset I) (i : I) (v : V) : ℝ :=
  q i v * min ((2:ℝ)^m) (∏ j ∈ U, W i j v (x j))

def Normal [Fintype V] (q : I → V → ℝ) (W : Table I V) (m C : ℝ)
    (x : I → V) (U : Finset I) (i : I) : Prop :=
  (∑ v, capped q W m x U i v) ≤ C

def Live (W B : Table I V) (x : I → V) :=
  Kernel (sample B x) ∧ ∀ i j, i ≠ j → W i j (x i) (x j) = (2:ℝ)^(sample B x i j)

structure Data [Fintype I] (q : I → V → ℝ) (W B : Table I V)
    (w : (I → V) → ℝ) (Z : ℝ) : Prop where
  init : ∀ i v, 0 ≤ q i v
  mult : ∀ i j u v, 0 ≤ W i j u v
  coeff : 0 ≤ Z
  ok : ∀ x, w x ≠ 0 → Live W B x
  density : ∀ x, w x ≠ 0 →
    w x ≤ Z * (∏ i, q i (x i)) * (2:ℝ)^mass (sample B x) univ

variable [Fintype I] [Fintype V]

def cylinder (w : (I → V) → ℝ) (S : Finset I) (a : I → V) : ℝ :=
  ∑ x, w x * flag (∀ i ∈ S, x i = a i)

/-- One order for the whole support, used for small prescribed sets. -/
def SmallGoal : Prop :=
  ∀ (I V : Type) [Fintype I] [Fintype V] (q : I → V → ℝ) (W B : Table I V)
    (w : (I → V) → ℝ) (Z m C : ℝ), Data q W B w Z → 0 ≤ C →
    ∀ (S : Finset I) (a : I → V) (π : I → ℕ), Set.InjOn π ↑(Sᶜ) →
    (∀ x, w x ≠ 0 → ∀ i j, sample B x i j ≤ 1) →
    (∀ x, w x ≠ 0 → ∀ i ∈ Sᶜ, Normal q W m C x (preceding S Sᶜ π i) i ∧
      load (sample B x) (preceding S Sᶜ π i) i ≤ m) →
    cylinder w S a ≤ Z * (∏ i ∈ S, q i (a i)) *
      (2:ℝ)^(((S.card:ℝ)*(S.card-1))/2) * C^(Sᶜ).card

/-- A separate order can be chosen after seeing every full assignment. -/
def LargeGoal : Prop :=
  ∀ (I V : Type) [Fintype I] [Fintype V] (q : I → V → ℝ) (W B : Table I V)
    (w : (I → V) → ℝ) (Z m C : ℝ), Data q W B w Z → 0 ≤ C →
    ∀ (F P : I → I → ℝ) (z E : ℝ), 0 ≤ m → z ≤ m →
    (∀ U, 2 * mass P U ≤ z * U.card) →
    (∀ U, |mass F U - mass P U| ≤ E) →
    (∀ x, w x ≠ 0 → ∀ U, |mass (sample B x) U - mass P U| ≤ E) →
    (∀ x, w x ≠ 0 → ∀ i, ∀ U, i ∉ U → Normal q W m C x U i) →
    ∀ S : Finset I, ∀ a : I → V, cylinder w S a * (2:ℝ)^(mass F S) ≤
      ((Fintype.card I:ℝ) + 1)^Fintype.card I * (Z * (∏ i ∈ S, q i (a i)) *
        (2:ℝ)^(z * S.card + 2*E) * C^(Sᶜ).card)

end Ramsey.CoreCost
