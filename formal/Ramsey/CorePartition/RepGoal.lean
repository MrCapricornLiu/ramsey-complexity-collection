module
public import Ramsey.CoreLocal.FourGoal
public import Ramsey.CoreLocal.Product
public import Ramsey.CorePartition.CollisionGoal

/-! # Selecting one cell in each position -/

@[expose] public section
noncomputable section
open scoped Classical BigOperators
open Finset
namespace Ramsey.CorePartition

open CoreCost CoreLocal

variable {I V C : Type}

structure Template (A : Table I V) : Prop where
  symm : ∀ i j u v, A i j u v = A j i v u
  lo : ∀ i j u v, 0 ≤ A i j u v
  hi : ∀ i j u v, A i j u v ≤ 1

/-- Zero the same-position entries only after evaluating the full block model. -/
def typed (c : I × V → C) (r : I → V) (J : C → C → ℝ) (i j : I) : ℝ :=
  if i = j then 0 else J (c (i,r i)) (c (j,r j))

/-- On the square before removing any same-position blocks. -/
def residual (A : Table I V) (c : I × V → C) (J : C → C → ℝ) : Table I V :=
  fun i j u v => (1 - defer (J (c (i,u)) (c (j,v)))) *
    (A i j u v - J (c (i,u)) (c (j,v)))

variable [Fintype V]

def fibre (c : I × V → C) (i : I) (t : C) : Finset V :=
  univ.filter (fun v => c (i,v) = t)

def volume (p : I → V → ℝ) (c : I × V → C) (i : I) (t : C) : ℝ :=
  ∑ v ∈ fibre c i t, p i v

/-- A zero-volume cell has probability zero of being selected. Define its
law as the original one to keep all averages normalized. -/
def within (p : I → V → ℝ) (c : I × V → C) (i : I) (t : C) (v : V) : ℝ :=
  if volume p c i t = 0 then p i v
  else if v ∈ fibre c i t then p i v / volume p c i t else 0

def selected (p : I → V → ℝ) (c : I × V → C) (r : I → V) (i : I) : V → ℝ :=
  within p c i (c (i,r i))

variable [Fintype I]

def inputCost (p : I → V → ℝ) (A : Table I V) : ℝ :=
  (∑ i, ∑ j, ∑ u, ∑ v, p i u * p j v * A i j u v) / 2

def RepresentativesGoal : Prop :=
  ∀ {I V C : Type} [Fintype I] [Nonempty I] [Fintype V] [Fintype C]
    {p : I → V → ℝ} {A : Table I V} {c : I × V → C} {η δ s : ℝ},
    ProductLaw p → Template A → Regular (mixedWeight p) (mixedKernel A) c η →
    0 < δ → δ ≤ 1/4 → 0 < s →
    4*η + 12/(Fintype.card I : ℝ) + Fintype.card I * Fintype.card C * s ≤ δ^2 →
    let J := CorePartition.density (mixedWeight p) (mixedKernel A) c
    ∃ r : I → V, (∀ i, s ≤ volume p c i (c (i,r i))) ∧
      mass (typed c r J) univ ≤ inputCost p A + δ*(Fintype.card I : ℝ)^2 ∧
      mixedC4 (selected p c r) (residual A c J) ≤ δ

end Ramsey.CorePartition
