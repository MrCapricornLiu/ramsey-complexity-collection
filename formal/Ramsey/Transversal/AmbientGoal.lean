module
public import Ramsey.Transversal.UpperGoal

/-! # Lists in a larger graph, including disjoint bipartite reservoirs -/
@[expose] public section
noncomputable section
open Finset Real
open scoped Classical BigOperators
namespace Ramsey.Transversal

variable {I V W : Type} [Fintype I] [Fintype V] [Fintype W]

/-- Each pair may access two arbitrary lists in one ambient fair graph. -/
def Ambient (g : BitsGraph W) (D : I → I → V → V → Prop) : Prop :=
  (∀ i j x y, D i j x y ↔ D j i y x) ∧
    ∀ i j, i ≠ j → ∃ (u v : V ↪ W) (s : Bool),
      ∀ x y, D i j x y → ¬ reservoir g s (u x) (v y)

def PlentifulIn (V : Type) [Fintype V] (g : BitsGraph W) (b η c : ℝ) : Prop :=
  ∀ (I : Type) [Fintype I] [Nonempty I], (Fintype.card I:ℝ) ≤ (Fintype.card V:ℝ)^b →
    ∀ D : I → I → V → V → Prop, Ambient g D → Induced D c →
      (Fintype.card V:ℝ)^((1-η)*(Fintype.card I:ℝ)) ≤ (number D:ℝ)

def AmbientDenseGoal : Prop :=
  ∀ p : ℕ, ∀ η c : ℝ, 0 < η → η < 1 → 0 ≤ c → c < threshold η →
    ∃ b : ℝ, 0 < b ∧ ∀ᶠ n : ℕ in Filter.atTop,
      ∀ (V W : Type) [Fintype V] [Fintype W], Fintype.card V = n →
        n ≤ Fintype.card W → Fintype.card W ≤ n^p →
        (𝔼 g : BitsGraph W, flag (¬ PlentifulIn V g b η c)) ≤ 1/(n:ℝ)

/-- A fixed embedding at each position is enough for the examples.
Equal labels in disjoint lists are never forbidden just because they are equal. -/
def lifted (u : I → V ↪ W) (H : I → I → V → V → Prop) (g : BitsGraph W) (s : Bool)
    (i j : I) (x y : V) : Prop :=
  i ≠ j ∧ (u i x = u j y ∨ ((H i j x y ∨ H j i y x) ∧ edge g (u i x) (u j y) ≠ s))

def AmbientMomentGoal : Prop :=
  ∀ {I V W : Type} [Fintype I] [Fintype V] [Fintype W]
    (u : I → V ↪ W) (s : Bool) (a : ℝ) (H : I → I → V → V → Prop),
    1 < Fintype.card V → Oriented H → Expensive H a →
    (𝔼 g, flag (¬ (number (lifted u H g s):ℝ) <
      (Fintype.card V:ℝ)^((1-a)*(Fintype.card I:ℝ)))) ≤ 1/(Fintype.card V:ℝ)

def AmbientCostGoal : Prop :=
  ∀ {I V W : Type} [Fintype I] [Fintype V] [Fintype W]
    (u : I → V ↪ W) (s : Bool) {c ε : ℝ} (H : I → I → V → V → Prop),
    1 < Fintype.card V → 0 < ε → 64 ≤ ε * Fintype.card V →
    (Fintype.card I:ℝ) / Fintype.card V ≤ ε * bits (Fintype.card V) / 4 →
    Oriented H → Outgoing H c ε →
    (𝔼 g, flag (¬ Induced (lifted u H g s) c)) ≤
      (Fintype.card I:ℝ)^2 * exp (-(ε^2*(Fintype.card V:ℝ)^2/8192))

def AmbientUpperGoal : Prop :=
  ∀ a c : ℝ, 0 < a → (a ≤ 1/2 ∨ a = 1) → threshold a < c →
    ∃ A : ℝ, 0 < A ∧ ∀ᶠ n : ℕ in Filter.atTop,
      ∀ (V : Type) [Fintype V], Fintype.card V = n →
      ∃ (I : Type) (_inst : Fintype I) (_ : Nonempty I) (H : I → I → V → V → Prop),
        Fintype.card I ≤ A * bits n ∧ Oriented H ∧
        ∀ (W : Type) [Fintype W] (u : I → V ↪ W),
          (𝔼 g : BitsGraph W, flag (¬ ∀ s, Induced (lifted u H g s) c ∧
            (number (lifted u H g s):ℝ) < (n:ℝ)^((1-a)*(Fintype.card I:ℝ)))) ≤ 4/(n:ℝ)

end Ramsey.Transversal
