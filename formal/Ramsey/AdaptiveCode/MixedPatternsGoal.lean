module
public import Ramsey.AdaptiveCode.MixedGoal

/-! # Simultaneous regularity patterns for a family of tests -/
@[expose] public section
noncomputable section
namespace Ramsey.AdaptiveCode

/-- Graph families and generator lists may vary across tests. The field and
the values of the shared scalar parameters are the same for every test. -/
def MixedPatternsGoal : Prop :=
  ∀ {ι X I σ J : Type} [DecidableEq ι] [Fintype ι] [Fintype X] [Fintype I]
    [Fintype σ] [Fintype J] (G : J → Family ι X) (A : J → I → X → MvPolynomial σ ℤ)
    (_ : ∀ j r x, RankEntry (A j r x)),
    ∃ C : Finset (J → Finset ι → Prop),
      (∀ (F : Type) [Field F] (z : σ → F),
        (fun j S => Regular (code (A j) F z) (G j) S) ∈ C) ∧
      Nat.clog 2 C.card ≤ 2 * (2 + Fintype.card σ *
        Nat.clog 2 (Fintype.card (J × Finset ι × Finset ι) * Fintype.card (ι → X) + 1) +
        Nat.clog 2 (Nat.clog 2 ((Fintype.card (ι → X)).factorial ^
          Fintype.card (J × Finset ι × Finset ι))))

end Ramsey.AdaptiveCode
