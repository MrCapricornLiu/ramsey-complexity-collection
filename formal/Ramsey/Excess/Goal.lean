module
public import Ramsey.Slice.Challenge

/-! # Quadratic additive cost with strict Ramsey inputs -/

@[expose] public section
noncomputable section
open scoped Classical BigOperators
open Function Finset Filter
open BinaryRamsey
namespace Ramsey.Excess

def Quadratic {m : ℕ} (G : SimpleGraph (Vert m)) : Prop :=
  Unsat G ∧ G.CliqueFree (3*m) ∧ G.IndepSetFree (3*m) ∧
  ∃ u, IsLeast (Core.subformulaSizes G) u ∧
    ∀ g : RG m, simple g = G →
      (∀ a s, s ∈ Critical.Counts (Core.inputs (Core.signed g)) a →
        m^2 < 2^56 * (s-u)) ∧
      (∀ a, 2*m+1 ≤ a →
        (∃ t ∈ Critical.Counts (Core.inputs (Core.signed g)) a, t ≤ u + (3*m*m+1)/2) ∧
        ∃ π : Parity.ProductProof (Parity.leaf (Positions m) g) a (2*u-1), π.used.card = u)

def Goal : Prop :=
  ∀ᶠ m : ℕ in atTop, ∃ G : SimpleGraph (Vert m),
    ∀ e : Equiv.Perm (Vert m), Quadratic (reindex e G)

end Ramsey.Excess
