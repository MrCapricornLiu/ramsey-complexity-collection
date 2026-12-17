module
public import Ramsey.AdaptiveCode.Proof

/-! # A deterministic obstruction for functional proofs -/
@[expose] public section
noncomputable section
open Finset
namespace Ramsey.AdaptiveCode

variable {ι V X F C : Type} [Field F]

def assignment (P : ι → X → V) (x : ι → X) (i : ι) := P i (x i)

def pull (F : Type) [Field F] (P : ι → X → V) : Arr ι V F →ₗ[F] Arr ι X F :=
  LinearMap.funLeft F F (assignment P)

def Lift (K : Family ι V) (P : ι → X → V) (G : Family ι X) : Prop :=
  ∀ S : Finset ι, S.card ≤ 2 → ∀ x, G.K S x → K.K S (assignment P x)

/-- Applies even if there are infinitely many products in the dictionary. -/
def SieveGoal : Prop :=
  ∀ {ι V X F C : Type} [Fintype ι] [Fintype X] [Nonempty X] [DecidableEq ι] [Field F]
    {K : Family ι V} {P : ι → X → V} {G : Family ι X} {U : Submodule F (X → F)}
    {D : C → ι → V → F} {q : ℕ},
    2 ≤ q → (1 : X → F) ∈ U → Lift K P G →
    (∀ S : Finset ι, S.card ≤ q → Regular U G S) →
    (∀ c, ∃ B : Finset ι, B.card < q ∧ ∀ i ∉ B, (fun x => D c i (P i x)) ∈ U) →
    ¬ Derive K D 1

end Ramsey.AdaptiveCode
