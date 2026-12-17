module
public import Ramsey.AdaptiveCode.UniformGoal
public import Ramsey.AdaptiveCode.Proof

/-! # Editing edges and approximating factors in the ambient vertex set -/
@[expose] public section
noncomputable section
open Finset
namespace Ramsey.AdaptiveCode

variable {ι V : Type}

def Fits (R : V → V → Prop) (E : Finset (V × V)) (pool : ι → Finset V)
    (K : Family ι V) : Prop :=
  ∀ S : Finset ι, S.card ≤ 2 → ∀ x : ι → V, (∀ i ∈ S, x i ∈ pool i) →
    (∀ i ∈ S, ∀ j ∈ S, i ≠ j → R (x i) (x j) ∧ (x i,x j) ∉ E) → K.K S x

/-- When all products have exact low-dimensional factors outside their
exceptional rows, there is no bound on the number of products allowed. -/
def HardOn [Fintype ι] (K : Family ι V) (m r : ℕ) : Prop :=
  ∀ (F : Type) [Field F] (W : ι → Submodule F (V → F)),
    (∀ i, Module.finrank F (W i) ≤ 2^r) →
      (¬ Derive K (freeDict W (16*r)) 1) ∧
      ∀ (C : Type) [Fintype C] (D : C → ι → V → F),
        Fintype.card C ≤ 2^(1024*r^2) →
        (∀ c, Approx W (2^(m-4096*r)) (16*r) (D c)) → ¬ Derive K D 1

def TransferGoal : Prop :=
  ∀ {V : Type} [Fintype V] {m k r : ℕ} {R : V → V → Prop}
    {E : Finset (V × V)} {pool : Fin k → Finset V} {K : Family (Fin k) V},
    Room m k r → Uniform R k r → E.card ≤ 2^(2*m-4096*r+1) →
    (∀ i, 2^(m-r) ≤ (pool i).card) →
    (∀ i j, i ≠ j → Disjoint (pool i) (pool j)) →
    Fits R E pool K → HardOn K m r

end Ramsey.AdaptiveCode
