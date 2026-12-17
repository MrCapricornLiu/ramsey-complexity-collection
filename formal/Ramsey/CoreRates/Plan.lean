module
public import Ramsey.CoreMix.RegimeGoal
public import Ramsey.CoreDrawScale.Goal
public import Ramsey.ReserveJanson.Growth

/-! # Choosing the two scales and the trimming parameters -/

@[expose] public section
noncomputable section
open scoped Classical BigOperators
open Function Finset Filter
namespace Ramsey.CoreRates

open CoreMix CoreFlow CoreLocal
open CoreDrawScale (tol)
open ReserveJanson (polynomial_decay bucketSize cutoff fullSize largeError localFloor)
open scoped Topology

def rate (b : ℝ) (m : ℕ) := (2:ℝ)^(b*(m:ℝ))

structure Rates where
  d : ℝ
  σ : ℝ
  τ : ℝ
  a : ℝ
  χ : ℝ
  ξ : ℝ
  ν : ℝ
  r : ℕ
  θ : ℝ

namespace Rates

variable (b : Rates)

def short (m : ℕ) : Test :=
  ⟨(1-3*b.σ)*m,rate (-2*b.σ) m,1,0⟩

def all (m : ℕ) : Test :=
  ⟨(m:ℝ),rate (-2*b.a) m,2 * rate (4*b.a) m,b.r⟩

def eta (m : ℕ) := rate (-(b.a/16)) m

def budget (m : ℕ) : Budget where
  short := b.short m
  all := b.all m
  s := cutoff m b.τ
  list := rate (b.σ/4) m
  η := b.eta m
  D := 2 * rate b.a m
  θ := b.θ
  τ := tol m
  L := (1-4*b.σ) * m
  M := (1-8*b.σ) * m
  H := rate (-1+2*b.a) m
  ζ := b.ξ^4+8*b.χ
  δ := b.a
  ν := b.ν
  z := (1-b.d) * m
  T := largeError m (b.d*b.τ/2)

def front (m : ℕ) : Front where
  b := b.budget m
  χ := b.χ
  Δ := b.σ*m
  ξ := b.ξ
  steps := ⌊b.σ*(m:ℝ)/4⌋₊
  floor := localFloor m b.a
  minimum := fullSize m 48 3

structure Good (b : Rates) : Prop where
  d : 0 < b.d ∧ b.d ≤ 1/4
  margin : 16*b.σ = b.d
  cutoff : 0 < b.τ ∧ b.τ ≤ b.σ
  small : 0 < b.a ∧ b.a ≤ b.d*b.τ/200
  cycles : 0 < b.χ ∧ b.χ ≤ b.σ/4 ∧ b.ξ^4+8*b.χ ≤ b.a^4
  window : 0 < b.ξ ∧ 2000*b.ξ ≤ b.σ^2*b.χ^2
  partition : 0 < b.ν ∧ b.ν ≤ b.a ∧ b.ν ≤ b.ξ ∧ 4*b.ν ≤ b.ξ^4
  repeatBound : 4 ≤ b.a * ((b.r:ℝ)+1)
  tilt : 0 ≤ b.θ
  decay : ∀ ε : ℕ → ℝ, (∀ᶠ m : ℕ in atTop, 0 ≤ ε m ∧ ε m ≤ rate (-(b.a/32)) m) →
    Tendsto (fun m => deficit (3*m) b.θ (tol m) (ε m) ((1-4*b.σ)*m) ((1-8*b.σ)*m))
      atTop (𝓝 0)
  lists : ∀ᶠ m : ℕ in atTop,
    (Count (Fin (3*m)) (ReserveJanson.cutoff m b.τ) : ℝ) ≤ rate (b.σ/4) m

end Rates

end Ramsey.CoreRates
