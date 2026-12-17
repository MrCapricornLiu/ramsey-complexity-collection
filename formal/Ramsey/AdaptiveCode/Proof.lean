module
public import Ramsey.Gate

/-! # Full-grid calculus with a dictionary for multiplication operands -/
@[expose] public section
noncomputable section
open Finset
namespace Ramsey.AdaptiveCode

variable {ι V F C : Type} [Fintype ι] [Field F]

/-- Locally valid inputs on at most two rows. The domain consists of
full assignments. Only the queried rows affect the value. -/
def Initial (K : Family ι V) (f : Arr ι V F) : Prop :=
  ∃ S : Finset ι, S.card ≤ 2 ∧
    (∀ x y : ι → V, (∀ i ∈ S, x i = y i) → f x = f y) ∧
    (∀ x, K.K S x → f x = 0)

def tensor (f : ι → V → F) : Arr ι V F := fun x => ∏ i, f i (x i)

def products (D : C → ι → V → F) :=
  Submodule.span F (Set.range fun c => tensor (D c))

/-- There is no cost on the conclusion of a step or on a linear
combination. The old line of each multiplication must have some
representation using products from the dictionary. -/
inductive Derive (K : Family ι V) (D : C → ι → V → F) : Arr ι V F → Prop
  | input {f} : Initial K f → Derive K D f
  | linear {f g} (a b : F) : Derive K D f → Derive K D g → Derive K D (a • f + b • g)
  | times {f} (i : ι) (u : V → F) : Derive K D f → f ∈ products D → Derive K D (gate i u f)

/-- Fewer than t exceptional rows, and at most e errors per other row. -/
def Approx (W : ι → Submodule F (V → F)) (e t : ℕ) (f : ι → V → F) : Prop :=
  ∃ B : Finset ι, B.card < t ∧ ∀ i ∉ B, ∃ g ∈ W i,
    ∃ E : Finset V, E.card ≤ e ∧ ∀ v ∉ E, f i v = g v

/-- No errors outside a set of fewer than t rows. -/
def Few (W : ι → Submodule F (V → F)) (t : ℕ) (f : ι → V → F) : Prop :=
  ∃ B : Finset ι, B.card < t ∧ ∀ i ∉ B, f i ∈ W i

def freeDict (W : ι → Submodule F (V → F)) (t : ℕ)
    (c : {f // Few W t f}) : ι → V → F := c.val

end Ramsey.AdaptiveCode
