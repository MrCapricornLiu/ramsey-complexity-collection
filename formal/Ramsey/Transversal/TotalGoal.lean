module
public import Ramsey.Transversal.AmbientGoal
public import Ramsey.Transversal.StepGoal

/-! # A total-cost criterion at logarithmic length -/
@[expose] public section
noncomputable section
open Finset Real
open scoped Classical BigOperators
namespace Ramsey.Transversal

variable {I V : Type} [Fintype I] [Fintype V]

def weight (D : I → I → V → V → Prop) (i j : I) : ℝ :=
  if i = j then 0 else density (D i j)

def expense (w : I → I → ℝ) (S : Finset I) : ℝ := ∑ i ∈ S, ∑ j ∈ S, w i j

def erased (S : Finset I) := Fintype.card I - S.card

/-- Only the size and the residual budget of the final set matter. -/
def PeelGoal : Prop :=
  ∀ {I : Type} [Fintype I] {c : ℝ} {M : ℕ} {w : I → I → ℝ},
    0 ≤ c → (∀ i, w i i = 0) → (∀ i j, w i j = w j i) → (∀ i j, 0 ≤ w i j) →
    expense w univ ≤ 2*c*M^2 →
    ∃ S : Finset I, erased S ≤ M ∧
      ∀ T ⊆ S, expense w T ≤ 2*c*(M - (erased S:ℝ)) * T.card

/-- Simultaneous rounding of diffuse distributions to shorter lists. -/
def RoundGoal : Prop :=
  ∀ {I V : Type} [Fintype I] [Fintype V] {L : ℕ} {u : ℝ}
    (D : I → I → V → V → Prop) (p : I → V → ℝ),
    1 ≤ L → 0 < u → (Fintype.card I:ℝ) ≤ L*u^2 →
    (∀ i j x y, D i j x y ↔ D j i y x) → (∀ i, Dist L (p i)) →
    ∃ e : I → Fin L ↪ V, (∀ i x, 0 < p i (e i x)) ∧
      ∀ i j, i ≠ j →
        density (fun x y => D i j (e i x) (e j y)) ≤ pair (D i j) (p i) (p j) + 2*u

def scaleGood (g : BitsGraph V) (m r : ℕ) (c : ℝ) : Prop :=
  (∃ K : ℕ, ∃ δ : ℝ, 1 ≤ K ∧ K ≤ 2^r ∧ 0 < δ ∧
    100000*(m:ℝ)^4*δ < 1 ∧ ∀ (I : Type) [Fintype I] (D : I → I → V → V → Prop),
      Admissible g D → ∀ i j, i ≠ j → CanFill (D i j) K δ) ∧
  ∀ (I : Type) [Fintype I] [Nonempty I], Fintype.card I ≤ 3*m →
    ∀ D : I → I → Fin (2^r) → Fin (2^r) → Prop, Ambient g D → Induced D c →
      ∃ x, Solution D x

def ScaleGoal : Prop :=
  ∀ (p : ℕ) (c : ℝ), 0 < c → c < 1/8 → ∀ᶠ m : ℕ in Filter.atTop,
    ∀ (V : Type) [Fintype V], Fintype.card V = 2^m →
      (𝔼 g : BitsGraph V, flag (¬ ∀ r : ℕ, 1 ≤ r → r ≤ m → m ≤ p*r → scaleGood g m r c)) ≤
        1/(m:ℝ)

/-- For a single branch the expense of a system is twice its total
number of forbidden entries divided by the square of the list size. -/
def TotalGoal : Prop :=
  ∀ C : ℝ, 0 ≤ C → C < 1/8 → ∀ᶠ m : ℕ in Filter.atTop,
    ∀ (V : Type) [Fintype V], Fintype.card V = 2^m →
      (𝔼 g : BitsGraph V, flag (¬ ∀ (I : Type) [Fintype I] [Nonempty I],
        Fintype.card I ≤ 3*m → ∀ D : I → I → V → V → Prop,
        Admissible g D → expense (weight D) univ ≤ 2*C*m^2 → ∃ x, Solution D x)) ≤ 1/(m:ℝ)

end Ramsey.Transversal
