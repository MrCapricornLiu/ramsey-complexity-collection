module
public import Ramsey.Unary.AdditionsGoal

/-! # Two further declarations for the vertex and fixed-level tests -/
@[expose] public section
noncomputable section
open Finset Filter Real
open scoped Classical
namespace Ramsey.Unary

open Pairs

def VertexGoal : Prop :=
  ∀ (V F : Type) [Fintype V] [Field F] (l : ℕ) [CharP F l] (R : V → V → Prop) (k : ℕ),
    (∃ x : V → F, VertexSolution R k x) ↔
      ∃ A : Finset V, complete R A ∧ A.card = k % l

def CeilingGoal : Prop :=
  ∀ (V F : Type) [Fintype V] [LinearOrder V] [Field F] (R : V → V → Prop)
    (b : Bool) (k n q : ℕ) (der : Sequence (Fin k) F R b n),
      der.charged q ⊆ cliques R q

end Ramsey.Unary
