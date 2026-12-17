module
public import Ramsey.Transversal.SamplingGoal

/-! # A smoothed logarithmic count on the full space of assignments -/
@[expose] public section
noncomputable section
open Finset Real
open scoped Classical BigOperators
namespace Ramsey.Transversal

variable {I V : Type} [Fintype I] [Fintype V]

def Active (D : I → I → V → V → Prop) (S : Finset I) (w : I → V → ℝ)
    (x : I → V) : Prop :=
  (∀ i ∈ S, 0 < w i (x i)) ∧ (∀ i ∈ S, ∀ j ∈ S, i ≠ j → ¬D i j (x i) (x j))

def score (D : I → I → V → V → Prop) (S : Finset I) (w : I → V → ℝ) : ℝ :=
  log ((𝔼 x, flag (Active D S w x)) + 1/(Fintype.card V:ℝ)^Fintype.card I)

def price (p : V → ℝ) : ℝ := ∑ x, p x * log (Fintype.card V*p x)

def startWeights (I V : Type) [Fintype V] (_ : I) (_ : V) : ℝ := 1/(Fintype.card V:ℝ)

def CountGoal : Prop :=
  ∀ {I V : Type} [Fintype I] [Fintype V] [Nonempty V] [DecidableEq I]
    (D : I → I → V → V → Prop),
    (∀ S w, -(Fintype.card I:ℝ)*log (Fintype.card V) ≤ score D S w) ∧
    (∀ w, 0 ≤ score D ∅ w) ∧
    (score D univ (startWeights I V) =
      log ((number D:ℝ)+1) - Fintype.card I*log (Fintype.card V)) ∧
    (∀ (S : Finset I) (w : I → V → ℝ) (i : I) (p : V → ℝ) (w' : V → I → V → ℝ),
      (∀ x, 0 ≤ p x) → (∑ x, p x) = 1 →
      (∀ x, 0 < p x → ∀ y, Active D (S.erase i) (w' x) y →
        Active D S w (Function.update y i x)) →
      (∑ x, p x * score D (S.erase i) (w' x)) - price p ≤ score D S w)

end Ramsey.Transversal
