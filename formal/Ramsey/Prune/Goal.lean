module
public import Ramsey.Prune.Random
public import Ramsey.Local.Simulate
public import Ramsey.CellTree.Inside

/-! # Unshared semantic trees and graphs with position-dependent labellings -/

@[expose] public section
noncomputable section
open scoped Classical BigOperators
open Function Finset Filter
namespace Ramsey.Prune

open BinaryRamsey Local CellTree
open Parity (K)

inductive Branch {σ : Type} (A : Set (Query σ)) (d : ℕ) :
    Line σ K → ℕ → Prop
  | leaf {C : Line σ K} {P : Query σ} (hc : Bound d C) (hp : P ∈ A)
      (hs : ∀ x, falsifies C x → booleanEval P x = 1) : Branch A d C 1
  | join {C D E : Line σ K} {l r : ℕ} (hc : Bound d C)
      (a : Branch A d D l) (b : Branch A d E r)
      (cover : ∀ x, falsifies C x → falsifies D x ∨ falsifies E x) : Branch A d C (l+r)

variable {m : ℕ}

abbrev Names (m : ℕ) := Position m → Equiv.Perm (Vert m)

/-- The names may depend on the graph. The signs below are for the clique
branch only, so the test also applies when the independent-set inputs change. -/
def Sound (G : SimpleGraph (Vert m)) (w : Names m) (P : Query (Variable m)) : Prop :=
  ∃ i j : Position m, i < j ∧ ∃ u v : Vert m, ¬ G.Adj (w i u) (w j v) ∧
    ∀ x : Assignment m, x none = true → booleanEval P x = 1 →
      atName i x = u ∧ atName j x = v

def Difficult (G : SimpleGraph (Vert m)) (d t : ℕ) : Prop :=
  ∀ w : Names m, ∀ A : Set (Query (Variable m)), (∀ P ∈ A, Sound G w P) →
    ∀ C l, Branch A d C l → (∀ x, falsifies C x) → 2^(3*t^2) ≤ l

def monomials (m d : ℕ) := ∑ j ∈ range (d+1), (3*m*m+1).choose j

structure Enough (m d n t p : ℕ) : Prop where
  space : 2*(3*m)*n ≤ 2^m
  count : monomials m d + (3*m)*n*(m+1) ≤ p
  scale : Scale (3*m) n t p

def failure (m d t : ℕ) :=
  𝔼 G : SimpleGraph (Vert m), flag (¬Difficult G d t)

def FiniteGoal : Prop :=
  ∀ (m d n t p : ℕ) [NeZero n], Enough m d n t p → failure m d t ≤ (1/2:ℝ)^t

def Goal : Prop :=
  ∀ a b : ℕ, 0 < b → a < 2*b →
    ∃ C : ℕ, 0 < C ∧ ∀ᶠ m : ℕ in atTop, ∀ d : ℕ, b*d*Nat.log 2 m ≤ a*m →
      failure m d (m/C) ≤ (1/2:ℝ)^(m/C)

end Ramsey.Prune
