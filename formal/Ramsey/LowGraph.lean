module
public import Ramsey.Amplification
public import Ramsey.Bridge

@[expose] public section
noncomputable section
open scoped BigOperators Classical
namespace Ramsey.Parity

/-- The adjacency bit in each column is a Boolean function of degree
at most d. This restriction is on the given labeling. -/
def LowGraph {m : ℕ} (d : ℕ) (g : RG m) : Prop :=
  ∀ y, (fun x => BinaryRamsey.bit (edge g x y)) ∈ V (Fin m) d

end Ramsey.Parity
