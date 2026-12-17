module
public import Ramsey.ReserveJanson.ThinGoal
public import Ramsey.Core.Values
public import Ramsey.Robust

/-! # The actual minimum over ordinary Ramsey clauses

The one-colour lower bound is used only through ThinGoal. In the upper
bound the first 2m positions suffice. The common value covers both ways
of counting clauses and all relabellings and bit representations.
-/

@[expose] public section
noncomputable section
open Finset Function Filter BinaryRamsey
open scoped Classical BigOperators Topology
namespace Ramsey.ReserveJanson

def RelabelGoal : Prop :=
  ∀ {m : ℕ} {g h : RG m} {σ : Equiv.Perm (Vertex m)},
    simple h = reindex σ (simple g) →
    Core.coreSizes (Core.signed h) = Core.coreSizes (Core.signed g)

def IndexLowerGoal : Prop :=
  ∀ {m u : ℕ} {ε : ℝ} {g : RG m}, ¬ Thin m ε (edge g) →
    u ∈ Core.coreSizes (Core.signed g) →
    2 * (1 - ε) * (m : ℝ)^2 * ((2 : ℝ)^m)^2 < (u : ℝ)

def IndexUpperGoal : Prop :=
  ∀ {m : ℕ} {g : RG m}, ¬ RamseyBad (Fin (2*m)) g →
    (2*m).choose 2 * (2^m)^2 ∈ Core.coreSizes (Core.signed g)

def UnorderedGoal : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (k : ℕ),
    (𝔼 g : BitsGraph V, flag (RamseyBad (Fin k) g)) ≤
      2 * ((Fintype.card V).choose k : ℝ) * ((2 : ℝ)⁻¹)^k.choose 2

def PrefixGoal : Prop :=
  ∀ m : ℕ, 2 ≤ m →
    (𝔼 g : RG m, flag (RamseyBad (Fin (2*m)) g)) ≤ 2 * (1/2 : ℝ)^m

def Optimum (m : ℕ) (ε : ℝ) (G : SimpleGraph (Vertex m)) : Prop :=
  ∃ u : ℕ, |(u : ℝ) / Fintype.card (ClauseIndex m) - 4/9| ≤ ε ∧
    u ≤ (2*m).choose 2 * (2^m)^2 ∧
    ∀ σ : Equiv.Perm (Vertex m), Unsat (reindex σ G) ∧
      IsLeast (Core.subformulaSizes (reindex σ G)) u ∧
      ∀ h : RG m, simple h = reindex σ G → IsLeast (Core.coreSizes (Core.signed h)) u

def OptimumGoal : Prop :=
  ∀ {m : ℕ} {g : RG m} {ε : ℝ}, 0 < m → 0 < ε →
    ¬ Thin m ε (edge g) → ¬ RamseyBad (Fin (2*m)) g → Optimum m ε (simple g)

def MinimumGoal : Prop :=
  ∀ ε : ℝ, 0 < ε → Tendsto
    (fun m => 𝔼 G : SimpleGraph (Vertex m), flag (Optimum m ε G)) atTop (𝓝 1)

end Ramsey.ReserveJanson
