module
public import Ramsey.SingleZero
public import Ramsey.EquationRamsey

@[expose] public section

/-! # Polynomial tests on a pair of vertex names -/

noncomputable section
open scoped Classical
open MvPolynomial
namespace Ramsey.Local

abbrev Pair (m : ℕ) := Fin m ⊕ Fin m
abbrev Point (m : ℕ) := Pair m → Bool

variable {m : ℕ}

def left (z : Point m) : Vert m := fun i => z (.inl i)
def right (z : Point m) : Vert m := fun i => z (.inr i)

def Bad (g : RG m) (c : Bool) (z : Point m) : Prop :=
  left z = right z ∨ edge g (left z) (right z) ≠ c

/-- Every nonzero word meets both off-diagonal colors. -/
def Rich (g : RG m) (r : ℕ) : Prop :=
  ∀ f : Point m → ZMod 2, f ∈ rm (ZMod 2) r → f ≠ 0 →
    ∀ c : Bool, ∃ z, f z ≠ 0 ∧ ¬Bad g c z

/-- Every bad pair lies in the support of a low-degree Boolean polynomial
whose entire support consists of bad pairs for that same selector. -/
def Pieces (g : RG m) (d : ℕ) : Prop :=
  ∀ c : Bool, ∀ z, Bad g c z →
    ∃ P : MvPolynomial (Pair m) (ZMod 2), P.totalDegree ≤ d ∧
      booleanEval P z = 1 ∧ ∀ w, booleanEval P w = 1 → Bad g c w

end Ramsey.Local
