module
public import Ramsey.CorePartition.GraphGoal
public import Ramsey.CoreFlow.DrawGoal

/-! # Initial order, restriction of the domains, and retained four-cycle control -/

@[expose] public section
noncomputable section
open Finset
open scoped Classical BigOperators
namespace Ramsey.CoreLocal

open CoreCost CoreFlow UniformMatrix

open CorePartition

variable {I V : Type} [Fintype I] [Fintype V]

/-- The law used by the flow is a restriction of the law selected by the seed. -/
structure Trimmed (W B U : Table I V) (p : I → V → ℝ) (T : I → Finset V)
    (π : I → ℕ) (H₀ χ M ζ : ℝ) : Prop where
  order : OrderOn univ π
  inj : Function.Injective π
  keep : ∀ i, 1 - χ ≤ ∑ v ∈ T i, p i v
  dominates : ∀ i v, restrict p T i v ≤ p i v / (1-χ)
  atoms : ∀ i, Dist (restrict p T i) (H₀ / (1-χ))
  start : ∀ j v, 0 < restrict p T j v → initial W B (restrict p T) π j v ≤ M
  cycles : mixedC4 (restrict p T) U ≤ ζ

/-- The window argument uses s consecutive cutoffs for every heavy label. -/
def Room (h s : ℕ) (χ Δ ξ ν ε : ℝ) : Prop :=
  0 < s ∧ 4*(s:ℝ) ≤ Δ ∧ 0 < χ ∧ χ ≤ 1/2 ∧ 0 ≤ ξ ∧ 0 ≤ ν ∧
    2*((h:ℝ)+1)*h*(ξ+ε+3*ν) ≤ s*Δ*χ^2

def TrimGoal : Prop :=
  ∀ {I V : Type} [Fintype I] [Nonempty I] [Fintype V]
    {W B U : Table I V} {H P : I → I → ℝ} {p : I → V → ℝ} {π : I → ℕ}
    {H₀ k η D z χ Δ ξ ν : ℝ} {s : ℕ},
    Integral W B → Marking W B H U → Kernel P →
    0 ≤ H₀ → H₀ ≤ k → 0 ≤ η → 0 ≤ D → CutAll W k η D →
    (∀ i, Dist (p i) H₀) → mixedC4 p U ≤ ξ^4 →
    (∀ S, |mass H S - mass P S| ≤ ν*(Fintype.card I : ℝ)^2) →
    OrderOn univ π → 0 ≤ z → (∀ j, load P (before π univ j) j ≤ z) →
    Room (Fintype.card I) s χ Δ ξ ν (η+D*k) →
    ∃ (T : I → Finset V) (π' : I → ℕ),
      Trimmed W B U p T π' H₀ χ (z+Δ+4*χ*Fintype.card I) (ξ^4+8*χ)

/-- A specialization to one seed, using the price and plan from the
prepared position graph. A single compatible seed is enough here. -/
def PreparedTrimGoal : Prop :=
  ∀ {I V G : Type} [Fintype I] [Nonempty I] [Fintype V] [Fintype G]
    {W B A : Table I V} {q : I → V → ℝ} {g : I → G} {E : G → G → Prop}
    {D : I → I → ℝ} {T : I → Finset V} {π : I → ℕ} {c H₀ k η N z χ Δ ξ ν : ℝ} {s M : ℕ},
    Prepared ν M A c q g E D → Template A → Integral W B →
    (∀ i j u v, CoreFlow.mark W B i j u v =
      (1 - reserved g E i j) * A i j u v + (W i j u v - 1)) →
    0 ≤ H₀ → H₀ ≤ k → 0 ≤ η → 0 ≤ N → CutAll W k η N →
    (∀ i, 0 < (T i).card) → (∀ i, 1 / ((T i).card : ℝ) ≤ H₀) →
    mixedC4 (flat T) (rest A D (reserved g E)) ≤ 2*(ν + 12/(Fintype.card I : ℝ)) →
    2*(ν + 12/(Fintype.card I : ℝ)) ≤ ξ^4 →
    OrderOn univ π → 0 ≤ z → (∀ j, load (plan D) (before π univ j) j ≤ z) →
    Room (Fintype.card I) s χ Δ ξ ν (η+N*k) →
    Marking W B (price D (reserved g E)) (rest A D (reserved g E)) ∧
    ∃ (Y : I → Finset V) (π' : I → ℕ),
      Trimmed W B (rest A D (reserved g E)) (flat T) Y π' H₀ χ
        (z+Δ+4*χ*Fintype.card I) (ξ^4+8*χ)

end Ramsey.CoreLocal
