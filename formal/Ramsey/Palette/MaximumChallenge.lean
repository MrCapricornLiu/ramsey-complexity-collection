module
public import Ramsey.Palette.Worst
public import Ramsey.Products
public import Ramsey.ResPC

@[expose] public section

/-! # A maximum of minima over vertex names

Every labeling in the support budget must have an attained minimum.
The maximum is also required to be attained. The explicit involution
is required to reach the lower bound, independently of the system.
It need not be a maximizer.
-/

noncomputable section
open BinaryRamsey Function Filter
open scoped Classical
namespace Ramsey.Palette.Maximum

variable {m : ℕ}

abbrev Names (m : ℕ) := Equiv.Perm (Vert m)
abbrev instanceGraph (p : Names m) := reindex p (baseGraph m)

def Represents (ρ : Names m → RG m) : Prop :=
  ∀ p, simple (ρ p) = instanceGraph p

def Worst (L : ℕ) (x y : ℝ) (costs : Names m → Set ℕ) : Prop :=
  let best := {t | ∃ p, p.support.card ≤ L ∧ IsLeast (costs p) t}
  let p := witness m (partBits m) (Nat.log 2 L)
  (∀ u, u.support.card ≤ L → (costs u).Nonempty) ∧
  (∀ t ∈ costs p, x ≤ (t:ℝ)) ∧
  ∃ t, IsGreatest best t ∧ x ≤ (t:ℝ) ∧ (t:ℝ) ≤ y

def Nodes (L : ℕ) (c : ℝ) (costs : Names m → Set ℕ) : Prop :=
  Worst L ((2:ℝ)^(c * ((m:ℝ)*Real.logb 2 L)))
    ((2:ℝ)^(64 * ((m:ℝ)*Real.logb 2 L))) costs

def Profile (a q m L : ℕ) (c : ℝ) : Prop :=
  let p := witness m (partBits m) (Nat.log 2 L)
  Involutive p ∧ p.support.card ≤ L ∧
  (∀ u : Names m, Branch.Unsat (instanceGraph u)) ∧
  Nodes L c (fun u : Names m =>
    {n | ∃ height, Branch.LiteralTree (instanceGraph u) ∅ ∅ height n}) ∧
  Nodes L c (fun u : Names m => {n | Nonempty (Branch.Refutation (instanceGraph u) n)}) ∧
  (∃ ρ : Names m → RG m, Represents ρ) ∧
  ∀ ρ : Names m → RG m, Represents ρ →
    Nodes L c (fun u => {n | Nonempty (Parity.Refutation (Parity.cliqueLeaf (ρ u)) n)}) ∧
    (∀ (F : Type) [Field F],
      Worst L (((m:ℝ)*Real.logb 2 L)/8192) (66*((m:ℝ)*Real.logb 2 L))
        (fun u => {d | PC (cliqueInputs (Positions m) F (ρ u)) d 1})) ∧
    Nodes L c (fun u => {t | ∃ n, ∃ π : Parity.ProductProof (Parity.cliqueLeaf (ρ u)) a n,
        π.used.card = t}) ∧
    (∀ (F : Type) [Field F] [Fintype F], Fintype.card F = q →
      Nodes L c (fun u => {n | Nonempty (ResPC (cliqueInputs (Positions m) F (ρ u)) a n)}))

def Goal : Prop :=
  ∀ a q : ℕ, 1 ≤ a → 2 ≤ q → ∃ c : ℝ, 0 < c ∧
    ∀ᶠ m : ℕ in atTop, ∀ L : ℕ, 2 * (2^partBits m)^2 ≤ L → L ≤ 2^m →
      Profile a q m L c

end Ramsey.Palette.Maximum
