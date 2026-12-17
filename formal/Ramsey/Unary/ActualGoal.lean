module
public import Ramsey.Unary.Count
public import Ramsey.Unary.Sequence
public import Ramsey.Unary.Pairs

/-! # Actual multiplication operands in the three encodings -/
@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical
namespace Ramsey.Unary

open MvPolynomial

namespace ProofList
variable {ι V F σ : Type} {n : ℕ} [Field F]

inductive Step (I : MvPolynomial σ F → Prop)
    (p : Fin n → MvPolynomial σ F) (i : Fin n) : Type
  | ax (h : I (p i))
  | linear (j k : Fin n) (hj : j < i) (hk : k < i) (a b : F)
      (he : p i = a • p j + b • p k)
  | times (j : Fin n) (hj : j < i) (v : σ) (he : p i = X v * p j)

structure Lines (I : MvPolynomial σ F → Prop) (n : ℕ) where
  p : Fin n → MvPolynomial σ F
  steps : ∀ i, Step I p i
  root : ∃ i, p i = 1

def Step.src {I : MvPolynomial σ F → Prop} {p : Fin n → MvPolynomial σ F}
    {i : Fin n} : Step I p i → Finset (Fin n)
  | .times j _ _ _ => {j}
  | _ => ∅

namespace Lines
variable {I : MvPolynomial σ F → Prop} (π : Lines I n)

def operands : Finset (Fin n) := univ.biUnion fun i => (π.steps i).src
def used : Finset (σ →₀ ℕ) := π.operands.biUnion fun i => (π.p i).support
def size := ∑ i, (π.p i).support.card

def charges (ok : (σ →₀ ℕ) → Prop) (names : (σ →₀ ℕ) → Finset V)
    (q : ℕ) : Finset (Finset V) :=
  (π.used.filter (fun e => ok e ∧ (names e).card = q)).image names

end Lines

variable [Fintype V]
inductive VertexInput (R : V → V → Prop) (k : ℕ) : MvPolynomial V F → Prop
  | bool (v : V) : VertexInput R k (X v ^ 2 - X v)
  | count : VertexInput R k ((∑ v, X v) - (k : MvPolynomial V F))
  | conflict {u v : V} (hu : u ≠ v) (hf : ¬R u v) : VertexInput R k (X u * X v)

def slotCharges {R : V → V → Prop} {A : ι → V → Prop}
    (π : Lines (Initial (F := F) R A) n) (q : ℕ) :=
  π.charges (valid R A) vset q

def vertexCharges {R : V → V → Prop} {k : ℕ} (π : Lines (VertexInput (F := F) R k) n) (q : ℕ) :=
  π.charges (fun e => ∀ u ∈ e.support, ∀ v ∈ e.support, u ≠ v → R u v) (fun e => e.support) q

end ProofList

open ProofList

def ActualListGoal : Prop :=
  ∀ (ι V F : Type) [Fintype V] [Field F] (R : V → V → Prop) (A : ι → V → Prop)
    (n q : ℕ) (π : Lines (Initial (F := F) R A) n),
  let C := slotCharges π q
  Proves R A q C (1 : MvPolynomial (ι × V) F) ∧ C.card ≤ π.used.card ∧ π.used.card ≤ π.size

def ActualVertexGoal : Prop :=
  ∀ (V F : Type) [Fintype V] [Field F] (R : V → V → Prop) (k n q : ℕ)
    (π : Lines (VertexInput (F := F) R k) n),
  let C := vertexCharges π q
  CountProves R k q C (1 : MvPolynomial V F) ∧ C.card ≤ π.used.card ∧ π.used.card ≤ π.size

open Pairs in
def ActualEditGoal : Prop :=
  ∀ (V F : Type) [Fintype V] [LinearOrder V] [Nonempty V] [Field F]
    (R H : V → V → Prop) (E : Finset (Finset V)) (k n q h : ℕ)
    (π : Sequence (Fin k) F H false n),
  (∀ u v, H u v → H v u) → (∀ E' ∈ E, E'.card = 2) →
  (∀ u v, R u v → ¬H u v → ({u,v} : Finset V) ∈ E) → 2 ≤ q → 2*q-1 ≤ h →
  ((cliques R h).card:ℝ)^2 ≤ 2*E.card * collision (cliques R h) 2 +
    2*(π.charged q).card * collision (cliques R h) q

end Ramsey.Unary
