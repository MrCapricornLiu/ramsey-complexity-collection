module
public import Ramsey.AdaptiveCode.TransferGoal
public import Ramsey.AdaptiveCode.SieveGoal

/-! # An event uniform over edits, orders, scalars and representations -/
@[expose] public section
noncomputable section
open Finset Filter
namespace Ramsey.AdaptiveCode

variable {V : Type} {k : ℕ}

def clique [LinearOrder V] (H : V → V → Prop) (k : ℕ) (sort : Bool) :
    Family (Fin k) V where
  K S x := ∀ i ∈ S, ∀ j ∈ S, i ≠ j → H (x i) (x j) ∧ (sort = true → i < j → x i < x j)
  empty _ := by simp
  shrink h hx := fun _ hi _ hj => hx _ (h hi) _ (h hj)
  locality h hx := by
    intro i hi j hj hij
    rw [← h i hi,← h j hj]
    exact hx _ hi _ hj hij

/-- Directed losses. On simple graphs every deleted edge is counted twice;
additions are free. -/
def Edit [Fintype V] (ε : ℝ) (R H : V → V → Prop) : Prop :=
  ∃ E : Finset (V × V), (E.card:ℝ) ≤ 2 * (Fintype.card V:ℝ)^(2-ε) ∧
    ∀ u v, R u v → (u,v) ∉ E → H u v

/-- The same restriction has to work for all generators of all rows.
The family G concerns only the selected points. -/
def View (K : Family (Fin k) V) (r : ℕ) : Prop :=
  ∀ (F : Type) [Field F] (W : Fin k → Submodule F (V → F)),
    (∀ i, Module.finrank F (W i) ≤ 2^r) →
    ∃ (P : Fin k → Domain r → V) (G : Family (Fin k) (Domain r))
      (U : Submodule F (Domain r → F)),
      Lift K P G ∧ (1 : Domain r → F) ∈ U ∧
        (∀ i, ∀ f ∈ W i, (fun x => f (P i x)) ∈ U) ∧
        ∀ S : Finset (Fin k), S.card ≤ 32*r → Regular U G S

abbrev scale (ε : ℝ) (m : ℕ) := ⌊ε/4096*m⌋₊
abbrev rate (ε : ℝ) := ε/8192

/-- The event permits all strict total orders, with or without sorting. -/
def Across [Fintype V] (R : V → V → Prop) (ε : ℝ) (k : ℕ)
    (Q : Family (Fin k) V → Prop) : Prop :=
  ¬ Unary.hasClique R k ∧ ∀ H, Edit ε R H → ∀ (_ : LinearOrder V) (sort : Bool),
    Q (clique H k sort)

def ViewGoal : Prop :=
  ∀ ε : ℝ, 0 < ε → ε ≤ 1 → ∀ᶠ m : ℕ in atTop,
    ∀ {V : Type} [Fintype V] [LinearOrder V], Fintype.card V = 2^m →
    Unary.probability (V := V) (1/2) (fun R =>
      ¬ Across R ε (3*m) (fun K => HardOn K m (scale ε m) ∧ View K (scale ε m))) ≤
      2 / (2:ℝ)^m

end Ramsey.AdaptiveCode
