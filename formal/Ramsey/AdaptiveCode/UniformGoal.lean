module
public import Ramsey.AdaptiveCode.RoomGoal
public import Ramsey.Unary.RealGraph

/-! # A graph event simultaneous in all fields and row spaces -/
@[expose] public section
noncomputable section
open Finset
namespace Ramsey.AdaptiveCode

abbrev width (k r : ℕ) := k*2^(704*r)*(2*2^(256*r))
abbrev Domain (r : ℕ) := Fin (2^(256*r))

variable {ι V X F : Type} [Field F]

def inside (R : V → V → Prop) (P : ι → X → V) : Family ι X where
  K S x := ∀ i ∈ S, ∀ j ∈ S, i ≠ j → R (P i (x i)) (P j (x j))
  empty _ := by simp
  shrink h hx := fun _ hi _ hj => hx _ (h hi) _ (h hj)
  locality h hx := by
    intro i hi j hj hij
    rw [← h i hi,← h j hj]
    exact hx _ hi _ hj hij

/-- On a subdomain, every row space maps into a common code, which
contains the constants and passes all relevant detection tests. -/
def Good [DecidableEq ι] (R : V → V → Prop) (P : ι → X → V)
    (W : ι → Submodule F (V → F)) (U : Submodule F (X → F)) (q : ℕ) : Prop :=
  (1 : X → F) ∈ U ∧ (∀ i, ∀ f ∈ W i, (fun x => f (P i x)) ∈ U) ∧
  ∀ S : Finset ι, S.card ≤ q → Regular U (inside R P) S

def Uniform [Fintype V] (R : V → V → Prop) (k r : ℕ) : Prop :=
  ∀ S : Fin k → Finset V, (∀ i, (S i).card = width k r) →
    (∀ i j, i ≠ j → Disjoint (S i) (S j)) →
    ∀ (F : Type) [Field F] (W : Fin k → Submodule F (V → F)),
      (∀ i, Module.finrank F (W i) ≤ 2^r) →
      ∃ (P : Fin k → Domain r → V) (U : Submodule F (Domain r → F)),
        (∀ i x, P i x ∈ S i) ∧ Good R P W U (32*r)

def UniformGoal : Prop :=
  ∀ {V : Type} [Fintype V] [LinearOrder V] {m k r : ℕ}, Room m k r →
    m ≤ 2^r → Fintype.card V = 2^m →
    Unary.probability (V := V) (1/2) (fun R => ¬ Uniform R k r) ≤ 1/((2^m:ℕ):ℝ)

end Ramsey.AdaptiveCode
