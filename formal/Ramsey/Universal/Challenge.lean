module
public import Ramsey.Products
public import Ramsey.Core.Actual

/-! # Completeness and semantic soundness for arbitrary finite CNFs

Clauses are signed literals. The upper bound uses only literal pivots and
weakening, hence gives a tree even in the parity model allowing reuse.
Every inference, including each weakening, costs one. An initial falsity
set in the semantic rules may be any subset of a single clause violation.
-/

@[expose] public section
noncomputable section
open scoped Classical
open Ramsey.Parity (Point ProductProof)
namespace Ramsey.Universal

variable {σ ι : Type}
abbrev Clause (σ : Type) := Finset (σ × Bool)
def Sat (x : Point σ) (C : Clause σ) : Prop :=
  ∃ l ∈ C, x l.1 = l.2

def Satisfiable (B : ι → Clause σ) : Prop :=
  ∃ x, ∀ i, Sat x (B i)

def Initial (B : ι → Clause σ) (L : Set (Point σ)) : Prop :=
  ∃ i, ∀ x ∈ L, ¬ Sat x (B i)

inductive Tree (B : ι → Clause σ) : Clause σ → ℕ → Prop
  | input (i : ι) : Tree B (B i) 1
  | weaken {C D n} (h : Tree B C n) (w : ∀ x, Sat x C → Sat x D) :
      Tree B D (n+1)
  | resolve {C n r} (z : σ) (h : Tree B (insert (z,false) C) n)
      (j : Tree B (insert (z,true) C) r) : Tree B C (n+r+1)

def Goal : Prop :=
  ∀ (σ ι : Type) [Fintype σ] (B : ι → Clause σ),
    (¬ Satisfiable B → ∃ n, n+1 = 3 * 2^Fintype.card σ ∧ Tree B ∅ n) ∧
    (Satisfiable B → (∀ n, ¬ Nonempty (Parity.Refutation (Initial B) n)) ∧
      (∀ w n, ¬ Nonempty (ProductProof (Initial B) w n)))

def CountGoal : Prop :=
  ∀ (σ ι : Type) [Fintype σ] (B : ι → Clause σ) (w u : ℕ),
    (∀ i, (B i).card ≤ w) → u ∈ Core.coreSizes B →
    ∃ n, ∃ π : ProductProof (Core.Actual B) w n,
      π.used.card ≤ u + u/2 ∧ π.used.card + 1 ≤ 2*u

end Ramsey.Universal
