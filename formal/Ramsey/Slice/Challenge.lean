module
public import Ramsey.Critical.Challenge

/-! # Worst-case separation for unweakened Ramsey inputs

The graphs must exclude both colours. The separation compares the
whole-proof product count against the minimum subformula in the original
clause semantics. The lower bound is independent of the factor degree.
-/

@[expose] public section
noncomputable section
open scoped Classical
open BinaryRamsey
namespace Ramsey.Slice

def Large {m : ℕ} (G : SimpleGraph (Vert m)) : Prop :=
  Unsat G ∧ G.CliqueFree (3*m) ∧ G.IndepSetFree (3*m) ∧
  ∃ u, IsLeast (Core.subformulaSizes G) u ∧
    ∀ g : RG m, simple g = G →
      (∀ a s, s ∈ Critical.Counts (Core.inputs (Core.signed g)) a →
        m^2 < 2^38 * (Nat.log 2 m+1) * (s-u)) ∧
      (∀ a, 2*m+1 ≤ a →
        (∃ t ∈ Critical.Counts (Core.inputs (Core.signed g)) a, t ≤ u + (3*m*m+1)/2) ∧
        ∃ π : Parity.ProductProof (Parity.leaf (Positions m) g) a (2*u-1), π.used.card = u)

def Goal : Prop :=
  ∀ m : ℕ, 2^24 ≤ m →
    ∃ G : SimpleGraph (Vert m), ∀ e : Equiv.Perm (Vert m), Large (reindex e G)

end Ramsey.Slice
