module
public import Ramsey.CoreMix.Goal
public import Ramsey.CoreLocal.TrimGoal
public import Ramsey.CorePartition.SeedGoal

/-! # A compatible family of laws with the normalization used by the record bound -/

@[expose] public section
noncomputable section
open scoped Classical BigOperators
open Function Finset Filter
namespace Ramsey.CoreMix

open CoreCost CoreFlow UniformMatrix CoreLocal CorePartition
open ReserveJanson (Placement Index Token Tuple Forbidden)
variable {k q : ℕ} {V : Type} {I : Type}

structure Front where
  b : Budget
  χ : ℝ
  Δ : ℝ
  ξ : ℝ
  steps : ℕ
  floor : ℝ
  minimum : ℝ

namespace Front

def H₀ (f : Front) := (1-f.χ) * f.b.H

structure Valid (f : Front) (k : ℕ) : Prop where
  budget : f.b.Valid k
  list : (Count (Fin k) f.b.s : ℝ) ≤ f.b.list
  high : 2 * (f.b.ν + 12 / (k:ℝ)) ≤ f.ξ^4
  room : Room k f.steps f.χ f.Δ f.ξ f.b.ν f.b.init
  loss : f.b.z + f.Δ + 4*f.χ*k ≤ f.b.M
  error : f.ξ^4+8*f.χ ≤ f.b.ζ
  z : 0 ≤ f.b.z
  floor : f.floor * f.b.H = 1
  pos : 0 < f.floor

end Front

/-- Multipliers on all position pairs, before and after reserving.
A positive multiplier on a nonreserved pair avoids the corresponding
forbidden entry. -/
structure Annotated (b : Budget) (R : Forbidden k V) (e : Fin k → Fin q → V)
    (F : Fin k → Fin k → ℝ) (A W B : Table (Fin k) (Fin q)) : Prop where
  weights : Integral W B
  rule : ∀ i j u v, CoreFlow.mark W B i j u v = (1-F i j) * A i j u v + (W i j u v - 1)
  short : CutAll W b.short.atom b.η b.D
  long : CutAll W b.all.atom b.η b.D
  live : ∀ i j, i < j → F i j = 0 → ∀ u v,
    W i j u v ≠ 0 → ¬ R i j (e i u) (e j v)

structure Masked (b : Budget) (R : Forbidden k V) (e : Fin k → Fin q → V)
    (A : Table (Fin k) (Fin q)) : Prop where
  template : Template A
  realize : ∀ (G : Type) (g : Fin k → G) (E : G → G → Prop),
    (∀ a, ¬ E a a) → (∀ a b, E a b ↔ E b a) →
    ∃ W B, Annotated b R e (reserved g E) A W B

/-- All numerical requirements after the construction of equal slices. -/
structure Large (f : Front) (T : Fin k → Finset (Fin q)) (K : Fin k → Finset (Index k))
    (L : ℕ) : Prop where
  localSize : ∀ i, f.floor ≤ (1-f.χ) * width T K L i
  total : ∀ i, f.minimum ≤ (L:ℝ)^(K i).card * ((1-f.χ) * width T K L i)

def CombineGoal : Prop :=
  ∀ {k q L M : ℕ} {V G : Type} [Fintype G] {f : Front}
    {R : Forbidden k V} {e : Fin k → Fin q → V} {A : Table (Fin k) (Fin q)}
    {g : Fin k → G} {E : G → G → Prop} {D : Fin k → Fin k → ℝ}
    {T : Fin k → Finset (Fin q)} {K : Fin k → Finset (Index k)}
    {active : Fin k → Fin q → Prop} {code : Fin k → Fin q → Token k L}
    {Z : Finset (Token k L)} {U : Token k L → Fin k → Finset (Fin q)} {c : ℝ},
    0 < k → 0 < q → f.Valid k → Masked f.b R e A →
    Prepared f.b.ν M A c (flat T) g E D → (∀ S, mass (charge D) S ≤ f.b.z*S.card) →
    Slices M e (retained g E) T K active code Z U → Large f T K L →
    (∀ z ∈ Z, mixedC4 (flat (U z)) (rest A D (reserved g E)) ≤ 2*(f.b.ν+12/(k:ℝ))) →
    ReserveJanson.Prepared q L f.b.s f.minimum f.floor f.b.T R

end Ramsey.CoreMix
