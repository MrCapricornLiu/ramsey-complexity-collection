module
public import Ramsey.TreeChallenge
public import Ramsey.Robust
public import Ramsey.Products
public import Ramsey.ResPC

@[expose] public section

/-! # The joint limiting statement for actual minimum costs

The exponent constant is outside every quantifier except those for
the two fixed cost parameters. The event takes all permutations, every
representation of each graph and all fields in the indicated classes.
Each minimum includes a witness that the cost is attained.
-/

noncomputable section
open scoped Classical BigOperators
open Filter Topology Ramsey
namespace BinaryRamsey.Minimum

variable {m : ℕ}

def Between (lo hi : ℝ) (costs : Set ℕ) : Prop :=
  ∃ t, IsLeast costs t ∧ lo ≤ (t:ℝ) ∧ (t:ℝ) ≤ hi

def Nodes (c : ℝ) (m : ℕ) (costs : Set ℕ) : Prop :=
  Between ((2:ℝ)^(c * (m:ℝ)^2)) ((2:ℝ)^(6*m^2)) costs

def Costs (a q : ℕ) (c : ℝ) (G : SimpleGraph (Vertex m)) : Prop :=
  Unsat G ∧
  Nodes c m {n | Nonempty (Refutation G n)} ∧
  Nodes c m {n | ParityTree G ∅ n} ∧
  ∀ g : RG m, simple g = G →
    Nodes c m {n | Nonempty (Parity.Refutation (Parity.leaf (Positions m) g) n)} ∧
    (∀ (F : Type) [Field F],
      Between ((m:ℝ)^2/2^15) (4*(m:ℝ)^2)
        {d | PC (ramseyInputs (Positions m) F g) d 1}) ∧
    Nodes c m {t | ∃ n, ∃ π : Parity.ProductProof (Parity.leaf (Positions m) g) a n,
      π.used.card = t} ∧
    (∀ (F : Type) [Field F] [Fintype F], Fintype.card F = q →
      Nodes c m {n | Nonempty (ResPC (ramseyInputs (Positions m) F g) a n)})

def success (a q : ℕ) (c : ℝ) (m : ℕ) : ℝ :=
  𝔼 G : SimpleGraph (Vertex m), if (∀ u : Equiv.Perm (Vertex m),
    Costs a q c (reindex u G)) then (1:ℝ) else 0

def Goal : Prop :=
  ∀ a q : ℕ, 1 ≤ a → 2 ≤ q → ∃ c : ℝ, 0 < c ∧
    Tendsto (success a q c) atTop (𝓝 1)

end BinaryRamsey.Minimum
