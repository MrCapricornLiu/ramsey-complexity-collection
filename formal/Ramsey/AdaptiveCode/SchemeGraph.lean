module
public import Ramsey.AdaptiveCode.Scheme

/-! # Apply the uniform sample to trials embedded in one random graph -/
@[expose] public section
noncomputable section
open scoped BigOperators
namespace Ramsey.AdaptiveCode

/-- The full event is an observable of the cross-row relations, so the
packing law applies even when witnesses are chosen after seeing the graph. -/
theorem scheme_rand {ι T J X I σ V : Type} [Fintype ι] [Fintype T] [Fintype J]
    [Fintype X] [Fintype I] [Fintype σ] [Fintype V] [DecidableEq ι] [DecidableEq T]
    [DecidableEq J] [DecidableEq X] [LinearOrder V] {d : T → ι → J → V}
    {q D : ℕ} {L N : ℝ} (hd : ChunkPacking d) (A : T → I → J → MvPolynomial σ ℤ)
    (hA : ∀ t i j, RankEntry (A t i j))
    (hJ : Fintype.card J = 2 * Fintype.card X)
    (hfit : (Fintype.card I + 1) * Fintype.card I * D ≤ Fintype.card X)
    (hdpos : 1 ≤ D) (hdsize : D ≤ Fintype.card X)
    (hlpos : 1 ≤ L) (hdim : (Fintype.card I : ℝ) ≤ L)
    (hnpos : 1 ≤ N) (hcap : (Fintype.card (ι → X) : ℝ) ≤ N)
    (herr : totalErr (Fintype.card ι) q D L N ≤ 1/4) :
    (𝔼 g : V × V → Bool, flag (∃ (F : Type) (_ : Field F) (z : σ → F),
      ∀ t, ¬ OK (cross (Unary.rand (· = true) g) (d t)) (A t) X F z q)) ≤
      2 * (2 : ℝ) ^ schemeBudget ι T J X σ * (1/2 : ℝ) ^ (Fintype.card T / 2) := by
  let failure (R : T → ChunkRel ι J) :=
    flag (∃ (F : Type) (_ : Field F) (z : σ → F), ∀ t, ¬ OK (R t) (A t) X F z q)
  exact (chunk_law hd failure).le.trans
    (scheme (ι := ι) (X := X) A hA hJ hfit hdpos hdsize hlpos hdim hnpos hcap herr)

end Ramsey.AdaptiveCode
