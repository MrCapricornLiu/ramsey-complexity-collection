module
public import Ramsey.EditNumbers
public import Ramsey.ArticleEdits

@[expose] public section

/-! # A separate binary encoding for each position

Each map from a name to its vertex may depend on the position.
Two equal names can now designate distinct vertices and conversely. -/

noncomputable section
open scoped BigOperators Classical
open Function BinaryRamsey
namespace Ramsey.Encoding

abbrev Names (m : ℕ) := Positions m → Equiv.Perm (Vert m)
abbrev pool (m b : ℕ) := 2^(m-3*b)

variable {m a b : ℕ}

def Compatible (L : Names m) (v : Equiv.Perm (Vert m)) (e : Fin a ⊕ Fin b ≃ Fin m)
    (p : Positions m → Vert a) : Prop :=
  ∀ i z, L i (embedLabel e p i z) = v (embedLabel e p i z)

def Pass (L : Names m) (e : Fin a ⊕ Fin b ≃ Fin m) (g : RG m) : Prop :=
  ∀ (F : Type) [Field F], ∃ (v : Equiv.Perm (Vert m)) (p : Positions m → Vert a),
    Injective p ∧ Compatible L v e p ∧ Tested F e p (fun x y => g (v x) (v y))

def input {F : Type} [Field F] (g : RG m) (L : Names m)
    (i j : Positions m) (x y : Vert m) : MvPolynomial (Variable m) F :=
  labelTest i x * labelTest j y * selector g (L i x) (L j y)

def inputs (F : Type) [Field F] (g : RG m) (L : Names m) :=
  {q : MvPolynomial (Variable m) F | ∃ i j, i ≠ j ∧ ∃ x y, q = input g L i j x y}

def leaf (g : RG m) (L : Names m) (U : Set (Assignment m)) : Prop :=
  ∃ i j, i ≠ j ∧ ∃ x y, ∀ a ∈ U, booleanEval (input (F:=Parity.K) g L i j x y) a = 1

end Ramsey.Encoding
