module
public import Ramsey.Union

/-! # Sparse row lists avoiding prescribed edits and errors -/
@[expose] public section
noncomputable section
open Finset
open scoped Classical
namespace Ramsey.AdaptiveCode

/-- Pools may overlap and the edited pairs may be directed. Each charge
has its own exceptional set of vertices in each row. -/
def ListsGoal : Prop :=
  ∀ (ι V C : Type) [Fintype ι] [Fintype V] [Fintype C] [DecidableEq V]
    (E : Finset (V × V)) (error : C → ι → Finset V) (pool : ι → Finset V)
    (a ℓ e t : ℕ), 0 < a → ℓ ≤ a → (∀ i, a ≤ (pool i).card) →
    (∀ c i, (error c i).card ≤ e) →
    (E.card : ℝ) * ((Fintype.card ι : ℝ) * ℓ / a)^2 +
      (Fintype.card C : ℝ) * 2^(Fintype.card ι) * ((ℓ : ℝ) * e / a)^t < 1 →
    ∃ S : ι → Finset V, (∀ i, S i ⊆ pool i ∧ (S i).card = ℓ) ∧
      (∀ i j, i ≠ j → ∀ u ∈ S i, ∀ v ∈ S j, (u,v) ∉ E) ∧
      ∀ c, #{i | (S i ∩ error c i).Nonempty} < t

end Ramsey.AdaptiveCode
