module
public import Ramsey.RestrictedRank

@[expose] public section

/-! # Polynomial calculus on Boolean functions with a common set of subcubes

All linear operations are free. At a multiplication, the derived operand
is in the span of the chosen subcubes. The multiplier may be any affine
function or any member of that span. The rules do not require a syntactic
derivation of the multiplier.
-/

noncomputable section
open scoped Classical BigOperators
open Finset MvPolynomial
namespace Ramsey.Sparse

abbrev Point (σ : Type) := σ → Bool
abbrev Func (σ F : Type) := Point σ → F
abbrev Term (σ : Type) := Finset (σ × Bool)
abbrev Low := Blocks.original

variable {σ F : Type} [Field F]

def bit (F : Type) [Field F] (z : σ) : Func σ F :=
  fun x => if x z then 1 else 0

def value (F : Type) [Field F] (b : Bool) : Func σ F :=
  if b then 1 else 0

def lit (F : Type) [Field F] (l : σ × Bool) : Func σ F :=
  if l.2 then bit F l.1 else 1 - bit F l.1

def cell (F : Type) [Field F] (T : Term σ) : Func σ F :=
  ∏ l ∈ T, lit F l

def space (F : Type) [Field F] (Γ : Finset (Term σ)) : Submodule F (Func σ F) :=
  Submodule.span F (cell F '' (Γ : Set (Term σ)))

def free (S : Finset σ) (T : Term σ) := T.filter fun z => z.1 ∉ S
def alive (S : Finset σ) (x : Point σ) (T : Term σ) : Prop :=
  ∀ l ∈ T, l.1 ∈ S → x l.1 = l.2

def pin (S : Finset σ) (x : Point σ) (f : Func σ F) : Func σ F :=
  fun y => f (fun z => if z ∈ S then x z else y z)

def Stable (J : Submodule F (Func σ F)) (D : ℕ) : Prop :=
  ∀ {a b : ℕ} {f g : Func σ F}, f ∈ Low σ F a → g ∈ Low σ F b →
    f ∈ J → a+b ≤ D → f*g ∈ J

def State (J : Submodule F (Func σ F)) (S : Finset σ) (x : Point σ) (t : ℕ) : Prop :=
  ∃ M ∈ Low σ F t, M ∉ J ∧ ∀ z ∈ S, M * (bit F z - value F (x z)) ∈ J

inductive Derives (A : Set (MvPolynomial σ F)) (Γ : Finset (Term σ)) : Func σ F → Prop
  | input {p} (hp : p ∈ A) : Derives A Γ (booleanEval p)
  | zero : Derives A Γ 0
  | add {f g} (hf : Derives A Γ f) (hg : Derives A Γ g) : Derives A Γ (f+g)
  | smul (c : F) {f} (hf : Derives A Γ f) : Derives A Γ (c • f)
  | mul {f g} (h : Derives A Γ f) (hf : f ∈ space F Γ)
      (hg : g ∈ Low σ F 1 ∨ g ∈ space F Γ) : Derives A Γ (f*g)

end Ramsey.Sparse
