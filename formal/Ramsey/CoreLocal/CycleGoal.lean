module
public import Ramsey.CoreLocal.Goal

/-! # Four-cycle transfer for the sampled marked graph -/

@[expose] public section
noncomputable section
open Finset
open scoped Classical BigOperators
namespace Ramsey.CoreLocal

open CoreCost CoreFlow UniformMatrix

variable {I V : Type}

/-- H is the proposed position matrix. U is the residual on the original label domains.
The identity gives the replacement rule for a marked edge under the W tilt. -/
structure Marking (W B : Table I V) (H : I → I → ℝ) (U : Table I V) : Prop where
  symm : ∀ i j a b, B i j a b = B j i b a
  target : ∀ i j, H i j = H j i
  bounded : ∀ i j a b, |B i j a b - H i j| ≤ 1
  residual : ∀ i j a b, |U i j a b| ≤ 1
  coeff : ∀ i j, |1 - H i j| ≤ 1
  identity : ∀ i j a b, W i j a b * (B i j a b - H i j) =
    U i j a b + (1 - H i j) * (W i j a b - 1)

def cycle (J : I → I → ℝ) (i j l r : I) :=
  J i j * J j l * J l r * J r i

def c4 [Fintype I] (J : I → I → ℝ) : ℝ :=
  𝔼 i, 𝔼 j, 𝔼 l, 𝔼 r, cycle J i j l r

/-- Four independent conditional label draws, even when positions coincide. -/
def lifted [Fintype V] (p : I → V → ℝ) (U : Table I V) (i j l r : I) : ℝ :=
  ∑ a, p i a * ∑ b, p j b * ∑ c, p l c * ∑ d, p r d *
    (U i j a b * U j l b c * U l r c d * U r i d a)

def mixedC4 [Fintype I] [Fintype V] (p : I → V → ℝ) (U : Table I V) : ℝ :=
  𝔼 i, 𝔼 j, 𝔼 l, 𝔼 r, lifted p U i j l r

def loss (h : ℕ) (A κ ζ ε : ℝ) :=
  growth h A - 1 + κ + growth h A * (ζ + 65536*h*ε + 12/(h:ℝ))

def CycleGoal : Prop :=
  ∀ {I V : Type} [Fintype I] [Nonempty I] [Fintype V]
    {W B U : Table I V} {H : I → I → ℝ} {k A η D κ ζ : ℝ}
    {x : I → V} {p : I → V → ℝ} {w : (I → V) → ℝ},
    CoreFlow.Matrix W → Marking W B H U →
    0 ≤ k → 1 ≤ A → 0 ≤ η → 0 ≤ D → CutAll W k η D →
    Flow W k A univ x p w → 1 - κ ≤ ∑ z, w z → mixedC4 p U ≤ ζ →
      observe w (fun z => c4 (sample B z - H)) ≤
        loss (Fintype.card I) A κ ζ (η + D*k)

/-- Simultaneous unnormalized induced edge sums. The event is measured
under the surviving subprobability, before any final conditioning. -/
def InducedGoal : Prop :=
  ∀ {I V : Type} [Fintype I] [Nonempty I] [Fintype V]
    {W B U : Table I V} {H : I → I → ℝ} {k A η D κ ζ : ℝ}
    {x : I → V} {p : I → V → ℝ} {w : (I → V) → ℝ},
    CoreFlow.Matrix W → Marking W B H U →
    0 ≤ k → 1 ≤ A → 0 ≤ η → 0 ≤ D → CutAll W k η D →
    Flow W k A univ x p w → 1 - κ ≤ ∑ z, w z → mixedC4 p U ≤ ζ →
    ∀ θ : ℝ, 0 < θ →
      event w (fun z => ∃ S : Finset I, θ*(Fintype.card I : ℝ)^2 <
        |mass (sample B z) S - mass H S|) ≤
          loss (Fintype.card I) A κ ζ (η + D*k) / (16*θ^4)

end Ramsey.CoreLocal
