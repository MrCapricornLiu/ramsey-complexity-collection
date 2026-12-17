module
public import Ramsey.Critical.Repeat
public import Ramsey.Local.Sharp

/-! # Simultaneous low degree and near-optimal costs

The reference quantity is the minimum number of original clauses in an
unsatisfiable subformula. The tree, the two equation systems and both
product conventions are all measured on the same graph and labeling.
-/

@[expose] public section
noncomputable section
open scoped Classical BigOperators
open BinaryRamsey
namespace Ramsey.Near

def Costs {m : ℕ} (g : RG m) (d v : ℕ) : Prop :=
  (∃ n, n+1 ≤ 2*v ∧
    Local.ClauseTree (ramseyInputs (Positions m) (ZMod 2) g) d ∅ n ∧
    Nonempty (ResPC (ramseyInputs (Positions m) (ZMod 2) g) d n) ∧
    Nonempty (StrictResPC (StrictResPC.clause (ZMod 2) ∘ Core.signed g) d n) ∧
    ∃ π : Parity.ProductProof (Parity.leaf (Positions m) g) d n,
      π.used.card ≤ v) ∧
  ∃ t ∈ Critical.Counts (Core.inputs (Core.signed g)) d, t ≤ v + (3*m*m+1)/2

def Result (m : ℕ) (G : SimpleGraph (Vert m)) : Prop :=
  Mass.Tight m G ∧ ∃ u, IsLeast (Core.subformulaSizes G) u ∧
    m^2*(2^m)^2 < 2^32*u ∧
    ∀ g : RG m, simple g = G →
      ∃ v, u ≤ v ∧ 4*(2*m+1)*v ≤ 4*(2*m+1)*u + (3*m).choose 2 * (2^m)^2 ∧
        Costs g (m + Local.gap m) v

def Goal : Prop :=
  ∀ m : ℕ, 65536 ≤ m →
    (𝔼 G : SimpleGraph (Vert m),
      flag (¬∀ u : Equiv.Perm (Vert m), Result m (reindex u G))) ≤ 4*(1/2:ℝ)^m

end Ramsey.Near
