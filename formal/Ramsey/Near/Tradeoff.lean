module
public import Ramsey.Near.Challenge
public import Ramsey.Window.Challenge

/-! # A common error bound at every intermediate degree -/

@[expose] public section
noncomputable section
open scoped Classical BigOperators
open BinaryRamsey
namespace Ramsey.Near.Tradeoff

def eta (m t : ℕ) : ℝ :=
  Real.sqrt m / t * Real.exp (-((t:ℝ)^2) / m)

def error (m t : ℕ) : ℝ :=
  2^39 * (eta m t + 1 / ((2:ℝ)^m)^2)

def Between (m t lo hi : ℕ) (S : Set ℕ) : Prop :=
  ∃ n, IsLeast S n ∧ lo ≤ n ∧ n ≤ hi ∧ (n:ℝ) ≤ (1 + error m t) * lo

def At {m : ℕ} (g : RG m) (u t : ℕ) : Prop :=
  let d := m+t
  ∃ v, u ≤ v ∧ (v:ℝ) ≤ u + 4 * ((3*m).choose 2 : ℝ) * ((2:ℝ)^m)^2 * eta m t ∧
    Costs g d v ∧
    Between m t (2*u-1) (2*v-1) {n |
      Local.ClauseTree (ramseyInputs (Positions m) (ZMod 2) g) d ∅ n} ∧
    Between m t (2*u-1) (2*v-1) {n |
      Nonempty (ResPC (ramseyInputs (Positions m) (ZMod 2) g) d n)} ∧
    Between m t (2*u-1) (2*v-1) {n |
      Nonempty (StrictResPC (StrictResPC.clause (ZMod 2) ∘ Core.signed g) d n)} ∧
    Between m t u v {s |
      ∃ n, ∃ π : Parity.ProductProof (Parity.leaf (Positions m) g) d n, π.used.card = s} ∧
    Between m t u (v+(3*m*m+1)/2) (Critical.Counts (Core.inputs (Core.signed g)) d) ∧
    ∀ a s, s ∈ Critical.Counts (Core.inputs (Core.signed g)) a → 8*u+m < 8*s+4

def Good (m h : ℕ) (G : SimpleGraph (Vert m)) : Prop :=
  Unsat G ∧ ∃ u, IsLeast (Core.subformulaSizes G) u ∧ m^2*(2^m)^2 < 2^32*u ∧
    ∀ g : RG m, simple g = G → ∀ t : ℕ, 1 ≤ t → h ≤ t → t < m → At g u t

def risk (m h : ℕ) : ℝ :=
  𝔼 G : SimpleGraph (Vert m), flag (¬∀ u : Equiv.Perm (Vert m), Good m h (reindex u G))

def Goal : Prop :=
  (∀ m : ℕ, 65536 ≤ m → risk m (Local.gap m) ≤ 4 * (1/2:ℝ)^m) ∧
    (∀ᶠ m : ℕ in Filter.atTop, risk m (Window.bits m + 2) ≤ 4 * (1/2:ℝ)^m)

end Ramsey.Near.Tradeoff
