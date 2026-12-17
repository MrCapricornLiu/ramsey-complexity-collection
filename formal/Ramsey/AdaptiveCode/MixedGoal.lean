module
public import Ramsey.AdaptiveCode.RankGoal
public import Ramsey.Glue

/-! # Symbolic rank queries for regularity of a generated row space -/
@[expose] public section
noncomputable section
open MvPolynomial
open scoped Classical
namespace Ramsey.AdaptiveCode

variable {ι X I σ : Type}

/-- Specialize the shared parameters and span the resulting row functions. -/
def code (A : I → X → MvPolynomial σ ℤ) (F : Type) [Field F] (z : σ → F) :
    Submodule F (X → F) :=
  Submodule.span F (Set.range fun r x => eval₂ (Int.castRingHom F) z (A r x))

/-- One index for every assignment and one for every generator on every
coordinate fiber. The same index type serves all graphs and all queries. -/
abbrev MixedCol (ι X I : Type) :=
  (ι → X) ⊕ ((i : ι) × ({j : ι // j ≠ i} → X) × I)

/-- Label the fiber of a full assignment by forgetting coordinate i. -/
def fiberKey (i : ι) (b : ι → X) : {j : ι // j ≠ i} → X := fun j => b j.val

variable [DecidableEq ι]

/-- Forbidden point masses and row generators supported on individual fibers.
Inactive columns are zero. Coordinates outside the queried set remain free. -/
def mixedMatrix (G : Family ι X) (A : I → X → MvPolynomial σ ℤ) (S J : Finset ι) :
    Matrix (ι → X) (MixedCol ι X I) (MvPolynomial σ ℤ) :=
  Matrix.of fun b c => match c with
    | .inl a => if ¬G.K S a ∧ b = a then 1 else 0
    | .inr ⟨i, a, r⟩ => if i ∈ J ∧ fiberKey i b = a then A r (b i) else 0

/-- The list of queries is indexed by two arbitrary subsets of the positions. -/
def mixedMatrices (G : Family ι X) (A : I → X → MvPolynomial σ ℤ)
    (p : Finset ι × Finset ι) := mixedMatrix G A p.1 p.2

/-- A single symbolic list works for all fields and all assignments of parameters. -/
def MixedGoal : Prop :=
  ∀ {ι X I σ : Type} [DecidableEq ι] [Fintype ι] [Fintype X] [Fintype I] [Fintype σ]
    (G : Family ι X) (A : I → X → MvPolynomial σ ℤ) (_ : ∀ r x, RankEntry (A r x)),
    (∀ S J b c, RankEntry (mixedMatrix G A S J b c)) ∧
    (∀ (F : Type) [Field F] (z : σ → F) (S J : Finset ι),
      ((mixedMatrix G A S J).map (eval₂ (Int.castRingHom F) z)).rank =
        Module.finrank F (mix (code A F z) G S J)) ∧
    (∀ (F K : Type) [Field F] [Field K] (z : σ → F) (w : σ → K),
      rankPattern (mixedMatrices G A) F z = rankPattern (mixedMatrices G A) K w →
      ∀ S, Regular (code A F z) G S ↔ Regular (code A K w) G S)

end Ramsey.AdaptiveCode
