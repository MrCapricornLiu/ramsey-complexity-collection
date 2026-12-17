module
public import Ramsey.Near.Challenge

/-! # Relative errors for attained minima under the same labeling -/

@[expose] public section
noncomputable section
open scoped Classical BigOperators
open BinaryRamsey Filter Topology
namespace Ramsey.Near

/-- A relative error at most 2^36 / m. -/
def Close (m b : ℕ) (S : Set ℕ) : Prop :=
  ∃ t, IsLeast S t ∧ b ≤ t ∧ m*t ≤ (m+2^36)*b

def Optima {m : ℕ} (g : RG m) (u d : ℕ) : Prop :=
  Close m (2*u-1) {n | Local.ClauseTree (ramseyInputs (Positions m) (ZMod 2) g) d ∅ n} ∧
  Close m (2*u-1) {n | Nonempty (ResPC (ramseyInputs (Positions m) (ZMod 2) g) d n)} ∧
  Close m (2*u-1) {n | Nonempty (StrictResPC (StrictResPC.clause (ZMod 2) ∘ Core.signed g) d n)} ∧
  Close m u {s | ∃ n, ∃ π : Parity.ProductProof (Parity.leaf (Positions m) g) d n,
    π.used.card = s} ∧
  Close m u (Critical.Counts (Core.inputs (Core.signed g)) d) ∧
  ∀ a s, s ∈ Critical.Counts (Core.inputs (Core.signed g)) a → 8*u+m < 8*s+4

def Joint (m : ℕ) (G : SimpleGraph (Vert m)) : Prop :=
  Result m G ∧ ∃ u, IsLeast (Core.subformulaSizes G) u ∧
    ∀ g : RG m, simple g = G → Optima g u (m + Local.gap m)

def success (m : ℕ) : ℝ :=
  𝔼 G : SimpleGraph (Vert m), flag (∀ u : Equiv.Perm (Vert m), Joint m (reindex u G))

def LimitGoal : Prop :=
  (∀ m : ℕ, 65536 ≤ m → 1-4*(1/2:ℝ)^m ≤ success m) ∧
    Tendsto success atTop (𝓝 1)

end Ramsey.Near
