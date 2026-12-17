module
public import Ramsey.Unary.Challenge
public import Ramsey.Unary.RealGraph
public import Ramsey.Unary.Packing
public import Ramsey.Unary.Count
public import Ramsey.Unary.Sequence

/-! # Random unary clique. Explicit statements with quantifiers in the event -/
@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical
namespace Ramsey.Unary

variable {V : Type} [Fintype V]

/-- Full-domain PC, with arbitrary reuse and either form of the row inputs. -/
def LineBound [LinearOrder V] (R : V → V → Prop) (ordered : Bool) (k q : ℕ) (s : ℝ) : Prop :=
  ∀ (F : Type) [Field F] (n : ℕ) (π : Sequence (Fin k) F R ordered n),
    s ≤ (π.charged q).card ∧ s ≤ π.monomials.card ∧ s ≤ π.size ∧ q+1 ≤ π.degree

def CountBound (R : V → V → Prop) (k q : ℕ) (s : ℝ) : Prop :=
  ∀ (F : Type) [Field F] (C : Finset (Finset V)),
    CountProves R k q C (1 : MvPolynomial V F) → s ≤ C.card

def Plain [LinearOrder V] (k q : ℕ) (s : ℝ) (R : V → V → Prop) : Prop :=
  ¬ hasClique R k ∧ LineBound R false k q s ∧ CountBound R k q s

/-- The order on vertices can be chosen after seeing the graph. -/
def Sorted (k q : ℕ) (s : ℝ) (R : V → V → Prop) : Prop :=
  ¬ hasClique R k ∧ ∀ (_ : LinearOrder V), LineBound R true k q s

structure Room (n k a q : ℕ) (p r s : ℝ) : Prop where
  n_pos : 1 ≤ n
  k_le : k ≤ n
  q_ge : 2 ≤ q
  p_pos : 0 < p
  p_le : p ≤ 1
  r_pos : 0 < r
  r_le : r ≤ 1
  s_pos : 0 < s
  price : s * r^q ≤ 1/2
  room : 256 * (q:ℝ) * Real.log ((n:ℝ)+1) ≤ r * a * p^(2*q-2)

def risk (n k : ℕ) (p : ℝ) : ℝ := (n:ℝ)^k * p^(k.choose 2) + 1/((n:ℝ)+1)

def FixedGoal : Prop :=
  ∀ (ι V : Type) [Fintype ι] [Fintype V] [LinearOrder V]
    (A : ι → V → Prop) (a q : ℕ) (p r s : ℝ),
    (∀ i, a ≤ (univ.filter (A i)).card) →
    Room (Fintype.card V) (Fintype.card ι) a q p r s →
    probability p (fun R => ¬ Result A q s R) ≤ risk (Fintype.card V) (Fintype.card ι) p

def PlainGoal : Prop :=
  ∀ (V : Type) [Fintype V] [LinearOrder V] (k q : ℕ) (p r s : ℝ),
    Room (Fintype.card V) k (Fintype.card V) q p r s →
    probability (V := V) p (fun R => ¬ Plain k q s R) ≤ risk (Fintype.card V) k p

def SortedGoal : Prop :=
  ∀ (V : Type) [Fintype V] [LinearOrder V] (k a q : ℕ) (p r s : ℝ),
    6*k*a ≤ Fintype.card V → Room (Fintype.card V) k a q p r s →
    probability (V := V) p (fun R => ¬ Sorted k q s R) ≤ risk (Fintype.card V) k p

def level (α d : ℝ) (k : ℕ) : ℕ := ⌊d*k/(2*α)⌋₊ + 1
def density (α : ℝ) (n k : ℕ) : ℝ := (n:ℝ) ^ (-α / (k:ℝ))
def price (α b d : ℝ) (n k : ℕ) : ℝ := (n:ℝ) ^ (b*d*k/(2*α)) / 2

/-- Lower endpoint is a constant depending only on the parameters. -/
def Large (α d : ℝ) (k : ℕ) : Prop :=
  2*α ≤ d*k ∧ α+2 ≤ (α-2)*k

def RangeGoal : Prop :=
  ∀ α b c d : ℝ, 2 < α → 0 < b → 0 ≤ c → 0 < d → b+c+d < 1 →
  ∀ᶠ n : ℕ in atTop, ∀ k : ℕ, Large α d k → (k:ℝ) ≤ (n:ℝ)^c →
    probability (V := Fin n) (density α n k)
      (fun R => ¬ Plain k (level α d k) (price α b d n k) R) ≤ 2/(n:ℝ)

def OrderedRangeGoal : Prop :=
  ∀ α b c d : ℝ, 2 < α → 0 < b → 0 ≤ c → 0 < d → b+2*c+d < 1 →
  ∀ᶠ n : ℕ in atTop, ∀ k : ℕ, Large α d k → (k:ℝ) ≤ (n:ℝ)^c →
    probability (V := Fin n) (density α n k)
      (fun R => ¬ Sorted k (level α d k) (price α b d n k) R) ≤ 2/(n:ℝ)

/-- At density 1/2, include all orders and both additional proof systems. -/
def HalfGoal : Prop :=
  ∀ γ : ℝ, 0 < γ → γ < 1/24 →
    ∃ d : ℝ, 0 < d ∧ d < 1/2 ∧ ∀ᶠ m : ℕ in atTop,
      let n : ℕ := 2^m
      let k : ℕ := 3*m
      let q := level 3 d k
      let s := (n:ℝ)^(γ*k)
      probability (V := Fin n) (1/2)
        (fun R => ¬ (Plain k q s R ∧ Sorted k q s R)) ≤ 4/(n:ℝ)

end Ramsey.Unary
