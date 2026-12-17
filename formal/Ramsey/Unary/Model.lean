module
public import Ramsey.Gate

@[expose] public section
/-! # Unary clique with row lists and literal vertex names

The index types are arbitrary finite types. R is the required pair
relation. For ordinary graphs it is adjacency and excludes loops.
A row has an allowed list A, with unit exclusions for unused variables.
-/
noncomputable section
open Finset MvPolynomial
open scoped Classical
namespace Ramsey.Unary

variable {ι V F : Type}

def grid (R : V → V → Prop) (A : ι → V → Prop) : Family ι V where
  K S x := (∀ i ∈ S, A i (x i)) ∧
    ∀ i ∈ S, ∀ j ∈ S, i ≠ j → R (x i) (x j)
  empty _ := by simp
  shrink h hx := ⟨fun _ hi => hx.1 _ (h hi), fun _ hi _ hj => hx.2 _ (h hi) _ (h hj)⟩
  locality h hx := by
    refine ⟨fun i hi => ?_, fun i hi j hj hij => ?_⟩
    · rw [← h i hi]; exact hx.1 i hi
    · rw [← h i hi, ← h j hj]; exact hx.2 i hi j hj hij

/-- Every set of at most w vertices has a common neighbor on each list.
There is no adjacency assumption on that set. -/
def Extend (R : V → V → Prop) (A : ι → V → Prop) (w : ℕ) : Prop :=
  ∀ i, ∀ W : Finset V, W.card ≤ w → ∃ v, A i v ∧ ∀ u ∈ W, R v u

def filterRows (A : ι → V → Prop) (B : V → Prop) : ι → V → Prop :=
  fun i v => A i v ∧ B v

/-- The code of constant functions on a row. -/
def base (V F : Type) [Field F] : Submodule F (V → F) where
  carrier := {f | ∀ u v, f u = f v}
  add_mem' := fun hf hg u v => congrArg₂ (· + ·) (hf u v) (hg u v)
  zero_mem' := fun _ _ => rfl
  smul_mem' := fun b _ hf u v => congrArg (b • ·) (hf u v)

def vset (e : (ι × V) →₀ ℕ) : Finset V := e.support.image Prod.snd

/-- A monomial can be nonzero on a locally consistent partial choice. -/
def valid (R : V → V → Prop) (A : ι → V → Prop) (e : (ι × V) →₀ ℕ) : Prop :=
  ∃ x : ι → V, (grid R A).K (e.support.image Prod.fst) x ∧
    ∀ z ∈ e.support, x z.1 = z.2

variable [Fintype V] [Field F]

/-- Standard position encoding with both functionality and Boolean axioms. -/
inductive Initial (R : V → V → Prop) (A : ι → V → Prop) :
    MvPolynomial (ι × V) F → Prop
  | boolean (z : ι × V) : Initial R A (X z ^ 2 - X z)
  | row (i : ι) : Initial R A ((∑ v : V, X (i,v)) - 1)
  | forbidden {i j : ι} (h : i ≠ j) {u v : V} (h' : ¬ R u v) :
      Initial R A (X (i,u) * X (j,v))
  | single (i : ι) {u v : V} (h : u ≠ v) : Initial R A (X (i,u) * X (i,v))
  | outside {i : ι} {v : V} (h : ¬ A i v) : Initial R A (X (i,v))

/-- A proof may only use multiplication operands whose locally valid
monomials on exactly q vertices draw those vertices from the charged family C.
Exponents, order, positions and reuse carry no extra charge. -/
inductive Proves (R : V → V → Prop) (A : ι → V → Prop) (q : ℕ)
    (C : Finset (Finset V)) : MvPolynomial (ι × V) F → Prop
  | input {p} (hp : Initial R A p) : Proves R A q C p
  | linear {p t} (a b : F) (hp : Proves R A q C p) (ht : Proves R A q C t) :
      Proves R A q C (a • p + b • t)
  | times {p} (z : ι × V) (hp : Proves R A q C p)
      (pay : ∀ e ∈ p.support, valid R A e → (vset e).card = q → vset e ∈ C) :
      Proves R A q C (X z * p)

end Ramsey.Unary
