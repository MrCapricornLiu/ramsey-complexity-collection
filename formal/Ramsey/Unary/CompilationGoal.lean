module
public import Ramsey.Unary.Sequence
public import Ramsey.Unary.Count

/-! # Exact transfer of a prescribed family of charges to a proof sequence -/
@[expose] public section
noncomputable section
open Finset Filter Real
open scoped Classical
namespace Ramsey.Unary

/-- A derivation from the vertex equations always yields an actual dynamic PC
sequence for full lists. It needs no charged vertex set outside the given budget. -/
def VertexTransferGoal : Prop :=
  ∀ (V F : Type) [Fintype V] [LinearOrder V] [Field F]
    (R : V → V → Prop) (k q : ℕ) (C : Finset (Finset V)),
  (∀ v, ¬ R v v) →
  CountProves R k q C (1 : MvPolynomial V F) →
  ∃ n, ∃ seq : Sequence (Fin k) F R false n, seq.charged q ⊆ C

/-- The same compilation theorem for a full-list derivation using the basic rules. -/
def CompilationGoal : Prop :=
  ∀ (ι V F : Type) [Fintype V] [LinearOrder ι] [LinearOrder V] [Field F]
    (R : V → V → Prop) (q : ℕ) (C : Finset (Finset V)),
  Proves R (fun (_ : ι) (_ : V) => True) q C (1 : MvPolynomial (ι × V) F) →
  ∃ n, ∃ seq : Sequence ι F R false n, seq.charged q ⊆ C

end Ramsey.Unary
