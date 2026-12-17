module
public import Ramsey.BranchSyntax

@[expose] public section

/-! # Binary search for a forbidden pair of names

An assignment supplies values for all bits but only values in S are fixed.
A path never has to ask for a bit that is fixed already. Each leaf has both
names in hand. Leaf depths may be smaller than the stated bound.
-/
noncomputable section
namespace BinaryRamsey.Branch
open Function

variable {m : ℕ}

/-- An ordinary bit query tree of depth at most the last index. -/
inductive Search (G : SimpleGraph (Vertex m)) :
    Finset (Variable m) → Assignment m → ℕ → Prop
  | leaf {S a n} (i j : Position m) (hij : i < j) (hi : ∀ r, (i, r) ∈ S)
      (hj : ∀ r, (j, r) ∈ S) (bad : ¬G.Adj (label a i) (label a j)) : Search G S a n
  | split {S a n} (z : Variable m) (hz : z ∉ S)
      (hf : Search G (insert z S) (update a z false) n)
      (ht : Search G (insert z S) (update a z true) n) : Search G S a (n+1)

end BinaryRamsey.Branch
