module
public import Ramsey.CellDag.Bands
public import Ramsey.Core.Values
public import Ramsey.Robust

/-! # Semantic equation DAGs below the local degree window -/

@[expose] public section
noncomputable section
open scoped Classical BigOperators
open Function Finset Filter
namespace Ramsey.CellDag

open BinaryRamsey

def excess (m : ℕ) := 8*m*roots m * (2^m)^2

def Costs {m : ℕ} (g : RG m) (u : ℕ) : Prop :=
  let A := ramseyInputs (Positions m) (ZMod 2) g
  (∀ d n, Nonempty (ResPC A d n) → 2*u ≤ n+1) ∧
  ∃ n, n+1 ≤ 2*u + excess m ∧ Nonempty (ResPC A (degree m) n)

def Typical {m : ℕ} (G : SimpleGraph (Vert m)) : Prop :=
  ∃ u, IsLeast (Core.subformulaSizes G) u ∧ m^2 * (2^m)^2 < 2^32*u ∧
    ∀ g : RG m, simple g = G → Costs g u

def Goal : Prop :=
  ∀ᶠ m : ℕ in atTop,
    (𝔼 G : SimpleGraph (Vert m), flag (¬∀ u : Equiv.Perm (Vert m), Typical (reindex u G)))
      ≤ 10 * (1/2:ℝ)^m

end Ramsey.CellDag
