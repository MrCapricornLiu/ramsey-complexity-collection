module
public import Ramsey.AdaptiveCode.FeatureCountGoal
public import Ramsey.AdaptiveCode.Proof

/-! # Polynomial calculus on arbitrary scalar features of each row -/
@[expose] public section
noncomputable section
open MvPolynomial
namespace Ramsey.AdaptiveCode

variable {ι V F ξ : Type} [Field F] [Fintype ι]

def read (z : ι → ξ → V → F) (p : MvPolynomial (ι × ξ) F) : Arr ι V F :=
  fun x => eval (fun b => z b.1 b.2 (x b.1)) p

/-- Degree bound only on multiplication operands. Any formal polynomial
evaluating to a permitted local input may be used as an axiom. -/
inductive Polynomial (K : Family ι V) (z : ι → ξ → V → F) (b : ℕ) :
    MvPolynomial (ι × ξ) F → Prop
  | input {f} : Initial K (read z f) → Polynomial K z b f
  | linear {f g} (a c : F) :
      Polynomial K z b f → Polynomial K z b g → Polynomial K z b (a • f + c • g)
  | times {f} (i : ι) (j : ξ) :
      Polynomial K z b f → f.totalDegree < b → Polynomial K z b (X (i,j) * f)

def PolynomialGoal : Prop :=
  ∀ {ι V F ξ : Type} [Fintype ι] [Field F] (K : Family ι V) (z : ι → ξ → V → F)
    (d t : ℕ) (p : MvPolynomial (ι × ξ) F),
    Polynomial K z (t*(d+1)) p →
    Derive K (freeDict (fun i => featureSpace (z i) d) t) (read z p)

end Ramsey.AdaptiveCode
