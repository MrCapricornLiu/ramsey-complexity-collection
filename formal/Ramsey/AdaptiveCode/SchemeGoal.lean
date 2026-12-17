module
public import Ramsey.AdaptiveCode.MixedGoal
public import Ramsey.AdaptiveCode.ChunkGoal

/-! # A uniform regularity sample for symbolic row generators -/
@[expose] public section
noncomputable section
open scoped Classical BigOperators
namespace Ramsey.AdaptiveCode

/-- Some common choice of distinct labels gives regularity on all small
sets of rows. The embedding may depend on the field, parameters and graph. -/
def OK {ι I J σ : Type} [DecidableEq ι] (R : ChunkRel ι J) (A : I → J → MvPolynomial σ ℤ)
    (X : Type) (F : Type) [Field F] (z : σ → F) (q : ℕ) : Prop :=
  ∃ e : X ↪ J, ∀ S : Finset ι, S.card ≤ q →
    Regular (code (fun i x => A i (e x)) F z) (chunkFamily R e) S

/-- The binary logarithm bound for v shared parameters and u rank queries
on matrices with h rows. -/
def budget (v u h : ℕ) : ℕ :=
  2 * (2 + v * Nat.clog 2 (u * h + 1) + Nat.clog 2 (Nat.clog 2 (h.factorial ^ u)))

/-- For each trial and both samples, query every relabeling and every pair
of row sets. The parameter count is independent of the number of trials. -/
abbrev schemeBudget (ι T J X σ : Type) [Fintype ι] [Fintype T] [Fintype J] [Fintype X]
    [Fintype σ] [DecidableEq ι] [DecidableEq J] [DecidableEq X] : ℕ :=
  budget (Fintype.card σ) (Fintype.card ((T × Bool × (X ↪ J)) × Finset ι × Finset ι))
    (Fintype.card (ι → X))

/-- One collection of independent trials works for all specializations.
Each specialization may use its own successful trial and embedding. -/
def SchemeGoal : Prop :=
  ∀ {ι T J X I σ : Type} [Fintype ι] [Fintype T] [Fintype J] [Fintype X] [Fintype I]
    [Fintype σ] [DecidableEq ι] [DecidableEq T] [DecidableEq J] [DecidableEq X]
    {q D : ℕ} {L N : ℝ} (A : T → I → J → MvPolynomial σ ℤ),
    (∀ t i j, RankEntry (A t i j)) →
    Fintype.card J = 2 * Fintype.card X →
    (Fintype.card I + 1) * Fintype.card I * D ≤ Fintype.card X →
    1 ≤ D → D ≤ Fintype.card X → 1 ≤ L → (Fintype.card I : ℝ) ≤ L →
    1 ≤ N → (Fintype.card (ι → X) : ℝ) ≤ N → totalErr (Fintype.card ι) q D L N ≤ 1/4 →
    (𝔼 ω : T → BitsGraph (ι × J), flag (∃ (F : Type) (_ : Field F) (z : σ → F),
      ∀ t, ¬ OK (chunkEdges (ω t)) (A t) X F z q)) ≤
      2 * (2 : ℝ) ^ schemeBudget ι T J X σ * (1/2 : ℝ) ^ (Fintype.card T / 2)

end Ramsey.AdaptiveCode
