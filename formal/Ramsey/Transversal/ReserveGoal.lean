module
public import Ramsey.Transversal.Average
public import Ramsey.Transversal.CountGoal

/-! # The exponential potential for all unprocessed positions -/
@[expose] public section
noncomputable section
open Finset Real
open scoped Classical
namespace Ramsey.Transversal

variable {I : Type} [Fintype I] {b : I → I → ℝ} {κ η : ℝ}

def surcharge (k : ℕ) (m κ δ ρ : ℝ) := 2/(m*κ) * (k*ρ+4*δ)

def reserve (P : Plan b κ η) (m δ ρ : ℝ) (S : Finset I) (s : I → ℝ) : ℝ :=
  ∑ j ∈ S, exp (κ*m/128 * (s j - (1 - P.F j - κ/4) + (1+κ/16) *
    ∑ i ∈ S, if P.priority j ≤ P.priority i then
      b j i/P.F i + surcharge (Fintype.card I) m κ δ ρ else 0))

def ReserveGoal : Prop :=
  ∀ {I V : Type} [Fintype I] [Fintype V] [DecidableEq I]
    {b : I → I → ℝ} {K : ℕ} {κ η m δ ρ U : ℝ},
    Control (Fintype.card V) (Fintype.card I) K m κ δ ρ U →
    (∀ i j, 0 ≤ b i j) →
    ∀ P : Plan b κ η,
    reserve P m δ ρ univ (fun _ => 0) ≤ Fintype.card I * exp (-(κ^2*m/1024)) ∧
    (∀ S s, 0 ≤ reserve P m δ ρ S s) ∧
    (∀ S s, reserve P m δ ρ S s < 1 → ∀ j ∈ S, s j ≤ 1 - P.F j - κ/4) ∧
    ∀ (S : Finset I) (s : I → ℝ) (i : I) (p : V → ℝ) (Y : V → I → ℝ),
      i ∈ S → (∀ j ∈ S, P.priority j ≤ P.priority i) → Dist K p →
      (∀ j ∈ S.erase i, ∀ x, 0 ≤ Y x j ∧ Y x j ≤ 4/m) →
      (∀ j ∈ S.erase i, av p (fun x => Y x j) ≤
        b j i/P.F i + surcharge (Fintype.card I) m κ δ ρ) →
      av p (fun x => reserve P m δ ρ (S.erase i) (fun j => s j + Y x j)) ≤
        reserve P m δ ρ S s

end Ramsey.Transversal
