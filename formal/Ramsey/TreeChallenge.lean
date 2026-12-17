module
public import Ramsey.Model

@[expose] public section

/-! # The tree version of the binary Ramsey problem

The clause, input and satisfaction definitions are the original ones.
There is no depth or regularity condition. Both copies of a subtree
count in the resolve constructor, even when the premises coincide.
-/

noncomputable section
open Filter Topology
open scoped BigOperators Classical
namespace BinaryRamsey

variable {m : ℕ}

/-- A derivation of a specified clause, counting all nodes. -/
inductive ParityTree (G : SimpleGraph (Vertex m)) : Clause m → ℕ → Prop
  | input {C} (start : IsInput G C) : ParityTree G C 1
  | weaken {C D n} (premise : ParityTree G C n)
      (sound : ∀ a, Sat a C → Sat a D) : ParityTree G D (n+1)
  | resolve {A B : Clause m} {l r} (f : Finset (Variable m))
      (left : ParityTree G (insert (f,false) A) l)
      (right : ParityTree G (insert (f,true) B) r) : ParityTree G (A ∪ B) (l+r+1)

namespace ParityTree

def Hard (c : ℝ) (G : SimpleGraph (Vertex m)) : Prop :=
  Unsat G ∧ ∀ n, ParityTree G ∅ n → (2:ℝ) ^ (c * (m:ℝ)^2) ≤ (n:ℝ)

def success (c : ℝ) (m : ℕ) : ℝ :=
  𝔼 G : SimpleGraph (Vertex m), if Hard c G then (1:ℝ) else 0

def Goal : Prop :=
  ∃ c : ℝ, 0 < c ∧ Tendsto (success c) atTop (𝓝 1)

def FiniteGoal : Prop :=
  ∀ m : ℕ, 2^19 ≤ m → 1 - 2 * (1/2:ℝ)^m ≤ success (1 / 2^37) m

/-- Existence of a counted tree on every unsatisfiable instance. -/
def Upper : Prop :=
  ∀ m, ∀ G : SimpleGraph (Vertex m), Unsat G →
    ∃ n, n+1 = 3 * 2^(3*m*m+1) ∧ ParityTree G ∅ n

end ParityTree
end BinaryRamsey
