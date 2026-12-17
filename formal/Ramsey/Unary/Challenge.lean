module
public import Ramsey.Unary.Chance

/-! # The local criterion and the charged-support bound -/
@[expose] public section
noncomputable section
namespace Ramsey.Unary

def Hard {ι V : Type} [Fintype V] (R : V → V → Prop) (A : ι → V → Prop)
    (q : ℕ) (s : ℝ) : Prop :=
  ∀ (F : Type) [Field F] (C : Finset (Finset V)),
    Proves R A q C (1 : MvPolynomial (ι × V) F) → s ≤ C.card

def LinkGoal : Prop :=
  ∀ (ι V F : Type) [DecidableEq ι] [Fintype V] [Nonempty V] [Field F]
    (R : V → V → Prop) (A : ι → V → Prop) (S J : Finset ι) (i : ι),
    (∀ x y, R x y → R y x) → i ∈ S → J ⊆ S.erase i →
    Extend R A (S.card - 1 + J.card) →
    Detects (base V F) (grid R A) S i J

def HittingGoal : Prop :=
  ∀ (ι V F : Type) [Fintype ι] [Fintype V] [Nonempty V] [Field F]
    (R : V → V → Prop) (A : ι → V → Prop) (q : ℕ) (C : Finset (Finset V))
    (B : V → Prop), (∀ x y, R x y → R y x) → (∀ v, ¬ R v v) → 2 ≤ q →
    Extend R (filterRows A B) (2*q-2) →
    Proves R A q C (1 : MvPolynomial (ι × V) F) →
      ∃ W ∈ C, W.card = q ∧ ∀ v ∈ W, B v

def CountingGoal : Prop :=
  ∀ (ι V F : Type) [Fintype ι] [Fintype V] [Nonempty V] [Field F]
    (R : V → V → Prop) (A : ι → V → Prop) (q D : ℕ) (C : Finset (Finset V))
    (r : ℝ), (∀ x y, R x y → R y x) → (∀ v, ¬ R v v) → 2 ≤ q →
    Many R A (2*q-2) D → 0 ≤ r → r ≤ 1 →
    Proves R A q C (1 : MvPolynomial (ι × V) F) →
      1 ≤ (C.card : ℝ) * r^q +
        loss (Fintype.card V) (Fintype.card ι) (2*q-2) ((1-r)^D)

def failure (n k a w D : ℕ) (p : ℝ) : ℝ :=
  (n : ℝ)^k * p^(k.choose 2) +
    loss n k w (Real.exp ((D:ℝ) - ((a-w:ℕ):ℝ) * p^w / 2))

/-- A graph with no k-clique and a lower bound simultaneous over fields. -/
def Result {ι V : Type} [Fintype ι] [Fintype V] (A : ι → V → Prop)
    (q : ℕ) (s : ℝ) (R : V → V → Prop) : Prop :=
  (¬ hasClique R (Fintype.card ι)) ∧ Hard R A q s

end Ramsey.Unary
