module
public import Ramsey.CorePartition.RepGoal

/-! # Heavy-position preprocessing before introducing shared seeds -/

@[expose] public section
noncomputable section
open scoped Classical BigOperators
open Finset
namespace Ramsey.CorePartition

open CoreCost CoreLocal

variable {I V G : Type}

def reserved (g : I → G) (E : G → G → Prop) (i j : I) : ℝ := flag (E (g i) (g j))

def price (D F : I → I → ℝ) (i j : I) : ℝ := (1 - F i j) * D i j

def rest (A : Table I V) (D F : I → I → ℝ) : Table I V :=
  fun i j u v => (1 - F i j) * (A i j u v - D i j)

def restrict (p : I → V → ℝ) (T : I → Finset V) (i : I) (v : V) : ℝ :=
  if v ∈ T i then p i v / (∑ u ∈ T i, p i u) else 0

def flat (T : I → Finset V) (i : I) (v : V) : ℝ :=
  if v ∈ T i then 1 / ((T i).card : ℝ) else 0

structure Prepared [Fintype I] [Fintype V] [Fintype G] (ν : ℝ) (M : ℕ)
    (A : Table I V) (init : ℝ) (q : I → V → ℝ)
    (g : I → G) (E : G → G → Prop) (D : I → I → ℝ) : Prop where
  groups : Fintype.card G ≤ M
  irreflexive : ∀ a, ¬ E a a
  symmetric : ∀ a b, E a b ↔ E b a
  model : Kernel D
  bound : ∀ i j, D i j ≤ 1
  cost : mass D univ ≤ init + ν*(Fintype.card I : ℝ)^2
  reserve : ∀ S, |mass (reserved g E) S - mass (plan D) S| ≤ ν*(Fintype.card I : ℝ)^2
  pay : ∀ S, |mass (price D (reserved g E)) S - mass (plan D) S| ≤ ν*(Fintype.card I : ℝ)^2
  cycles : mixedC4 q (rest A D (reserved g E)) ≤ ν

def PartitionGoal : Prop :=
  ∀ ν : ℝ, 0 < ν → ∃ M H : ℕ,
  ∀ {I V : Type} [Fintype I] [Nonempty I] [Fintype V]
    {p : I → V → ℝ} {A : Table I V},
    H ≤ Fintype.card I → ProductLaw p → Template A →
    ∃ (G : Type) (_ : Fintype G) (g : I → G) (E : G → G → Prop)
      (D : I → I → ℝ) (T : I → Finset V),
      (∀ i, 9/(Fintype.card I : ℝ)^2 ≤ ∑ u ∈ T i, p i u) ∧
      Prepared ν M A (inputCost p A) (restrict p T) g E D

def UniformGoal : Prop :=
  ∀ ν : ℝ, 0 < ν → ∃ M : ℕ, ∀ᶠ m : ℕ in Filter.atTop,
  ∀ {q : ℕ}, 0 < q → ∀ {A : Table (Fin (3*m)) (Fin q)}, Template A →
    ∃ (G : Type) (_ : Fintype G) (g : Fin (3*m) → G) (E : G → G → Prop)
      (D : Fin (3*m) → Fin (3*m) → ℝ) (T : Fin (3*m) → Finset (Fin q)),
      (∀ i, q ≤ m^2 * (T i).card) ∧
      Prepared ν M A (inputCost (fun _ _ => 1/(q:ℝ)) A) (flat T) g E D

end Ramsey.CorePartition
