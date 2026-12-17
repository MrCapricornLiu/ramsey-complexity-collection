module
public import Ramsey.Critical.Challenge

/-! # Can one extra clause save strict proof cost?

We quantify over actual clauses of CNFs. Every refuting subformula
must contain all original clauses. Cost counts the distinct nonzero
products in the entire proof, with no bound on the number of lines.
-/

@[expose] public section
noncomputable section
open scoped Classical
namespace Ramsey.Redundant

abbrev Row (σ : Type) := Finset (σ × Bool)

variable {I σ : Type}

def more (B : I → Row σ) (C : Row σ) : Option I → Row σ
  | none => C
  | some i => B i

def UniqueCore (B : I → Row σ) (C : Row σ) : Prop :=
  ∀ U : Finset (Option I),
    (¬ ∃ x : σ → Bool, ∀ i ∈ U, ∃ l ∈ more B C i, x l.1 = l.2) ↔
      ∀ i : I, some i ∈ U

def Cost (B : I → Row σ) (w : ℕ) := Critical.Counts (Core.inputs B) w

def UnitGoal : Prop :=
  ∀ (σ I : Type) [Fintype σ] [Fintype I] (B : I → Row σ) (C : Row σ),
    UniqueCore B C → C.card = 1 →
    ∀ w t : ℕ, t ∈ Cost (more B C) w → ∃ s ∈ Cost B w, s ≤ t

abbrev Var (n : ℕ) := Bool ⊕ Fin n

def BinaryGoal : Prop :=
  ∀ n : ℕ, 6 ≤ n →
    ∃ (I : Type) (h : Fintype I) (B : I → Row (Var n)) (C : Row (Var n)),
      let u := 2*n+2+n.choose 2
      @Fintype.card I h = u ∧ C.card = 2 ∧ UniqueCore B C ∧
      IsLeast (Core.coreSizes B) u ∧ IsLeast (Core.coreSizes (more B C)) u ∧
      ∀ w, 2 ≤ w → IsLeast (Cost B w) (u+n/2) ∧ IsLeast (Cost (more B C) w) (u+2)

end Ramsey.Redundant
