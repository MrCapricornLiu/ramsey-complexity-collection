module
public import Ramsey.Local.Search
public import Ramsey.Local.Simulate
public import Ramsey.ReserveJanson.MinimumGoal

/-! # Unshared search trees for the ordinary binary Ramsey formula

The degree uses the integer logarithm rounded down. A query-tree budget
counts reachable leaves. The semantic clause tree is charged for all its
nodes, with the two premise trees counted separately at every inference.
-/

@[expose] public section
noncomputable section
open Finset Function Filter BinaryRamsey
open scoped Classical BigOperators Topology
namespace Ramsey.CoreTree

variable {m : ℕ}

def degree (m : ℕ) := m + Nat.log 2 m + 2
def count (m k : ℕ) := k.choose 2 * (2^m)^2
def leaves (m : ℕ) := count m (2*m)

def Trees (g : RG m) (d L : ℕ) : Prop :=
  let A := ramseyInputs (Positions m) (ZMod 2) g
  Local.Tree A d Set.univ L ∧
  ∃ n, n+1 ≤ 2*L ∧ Local.ClauseTree A d ∅ n ∧ Nonempty (ResPC A d n) ∧
    ∃ π : Parity.ProductProof (Parity.leaf (Positions m) g) d n, 2*π.used.card ≤ n+1

/-- Lower bounds hold without imposing any restriction on the degree. -/
def Lower (g : RG m) (u : ℕ) : Prop :=
  let A := ramseyInputs (Positions m) (ZMod 2) g
  ∀ d n : ℕ, (Local.Tree A d Set.univ n → u ≤ n) ∧
    (Local.ClauseTree A d ∅ n → 2*u ≤ n+1) ∧ (Nonempty (ResPC A d n) → 2*u ≤ n+1) ∧
    ∀ π : Parity.ProductProof (Parity.leaf (Positions m) g) d n,
      2*u ≤ n+1 ∧ u ≤ π.used.card

def FiniteGoal : Prop :=
  ∀ {m k d : ℕ} {g : RG m}, k ≤ 3*m → m ≤ d → 1 ≤ d →
    Local.Pieces g d → ¬ RamseyBad (Fin k) g → Trees g d (count m k)

def LowerGoal : Prop :=
  ∀ {m u : ℕ} {g : RG m}, IsLeast (Core.coreSizes (Core.signed g)) u → Lower g u

def Typical (m : ℕ) (G : SimpleGraph (Vertex m)) : Prop :=
  ∀ σ : Equiv.Perm (Vertex m), Unsat (reindex σ G) ∧
    ∀ g : RG m, simple g = reindex σ G → Trees g (degree m) (leaves m)

def UpperGoal : Prop :=
  ∀ᶠ m : ℕ in atTop, (𝔼 G : SimpleGraph (Vertex m), flag (¬Typical m G)) ≤
    5 * (1/2 : ℝ)^m

def SuccessGoal : Prop :=
  Tendsto (fun m => 𝔼 G : SimpleGraph (Vertex m), flag (Typical m G)) atTop (𝓝 1)

/-- A single value u works for all representations. The comparison for
semantic trees uses the actual node counts, including the minus one. -/
def Optimal (m : ℕ) (ε : ℝ) (G : SimpleGraph (Vertex m)) : Prop :=
  ∃ u : ℕ, 0 < u ∧ |(u : ℝ) / Fintype.card (ClauseIndex m) - 4/9| ≤ ε ∧
    (leaves m : ℝ) ≤ (1+ε) * u ∧
    (2*(leaves m : ℝ)-1) ≤ (1+ε) * (2*(u : ℝ)-1) ∧
    ∀ σ : Equiv.Perm (Vertex m), Unsat (reindex σ G) ∧
      IsLeast (Core.subformulaSizes (reindex σ G)) u ∧
      ∀ g : RG m, simple g = reindex σ G →
        IsLeast (Core.coreSizes (Core.signed g)) u ∧ Lower g u ∧ Trees g (degree m) (leaves m)

def OptimalGoal : Prop :=
  ∀ ε : ℝ, 0 < ε → Tendsto
    (fun m => 𝔼 G : SimpleGraph (Vertex m), flag (Optimal m ε G)) atTop (𝓝 1)

end Ramsey.CoreTree
