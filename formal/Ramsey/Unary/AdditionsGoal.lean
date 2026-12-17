module
public import Ramsey.Unary.EditGoal
public import Ramsey.Unary.BlocksGoal

/-! # Unbounded ambient sets, the fixed-layer endpoint and small characteristic -/
@[expose] public section
noncomputable section
open Finset Filter Real
open scoped Classical
namespace Ramsey.Unary


open scoped Topology

def AnyGoal : Prop :=
  ∀ α b c d : ℝ, 2 < α → 0 < b → 0 ≤ c → 0 < d → b+c+d < 1 →
  ∀ᶠ a : ℕ in atTop, ∀ k : ℕ, Large α d k → (k:ℝ) ≤ (a:ℝ)^c →
    ∀ (V : Type) [Fintype V] [LinearOrder V], a ≤ Fintype.card V →
    ∀ A : Fin k → V → Prop, (∀ i, (univ.filter (A i)).card = a) →
      probability (V := V) (density α a k)
        (fun R => ¬ ListsHard A (level α d k) (price α b d a k) R) ≤ 2/(a:ℝ)

/-- The entire level of cliques falls short of the endpoint, already on the original graph. -/
def LevelGoal : Prop :=
  Tendsto (fun m : ℕ =>
    let n : ℕ := 2^m
    let k : ℕ := 3*m
    let q : ℕ := 2*(m/3)
    let s := (n:ℝ)^((4/27:ℝ)*k)
    probability (V := Fin n) (1/2) (fun R =>
      hasClique R k ∨ s ≤ ((Pairs.cliques R q).card:ℝ))) atTop (𝓝 0)

/-- The cardinality equation is interpreted in the field. -/
def VertexSolution {V F : Type} [Fintype V] [Field F]
    (R : V → V → Prop) (k : ℕ) (x : V → F) : Prop :=
  (∀ v, x v^2 - x v = 0) ∧ ((∑ v, x v) - (k:F) = 0) ∧
  ∀ u v, u ≠ v → ¬ R u v → x u * x v = 0

def SmallChar {V : Type} [Fintype V] (R : V → V → Prop) (k : ℕ) : Prop :=
  ∀ (F : Type) [Field F] (l : ℕ) [CharP F l], 0 < l → l ≤ k →
    ∃ x : V → F, VertexSolution R k x

def SmallCharGoal : Prop :=
  ∀ ε : ℝ, 0 < ε → ε ≤ 1 →
    Tendsto (fun m : ℕ =>
      probability (V := Fin (2^m)) (1/2) (fun R =>
        ¬ ∀ H, Loss ε R H → SmallChar H (3*m))) atTop (𝓝 0)

def OrderedHalfGoal : Prop :=
  ∀ ε γ : ℝ, 0 < ε → ε ≤ 1 → 0 < γ →
    γ < min ε (1/2)*(1-min ε (1/2))/6 →
    ∃ d : ℝ, 0 < d ∧ d < min ε (1/2) ∧ 6*γ < d*(1-d) ∧
    ∀ᶠ m : ℕ in atTop, let n : ℕ := 2^m
                     let k : ℕ := 3*m
                     probability (V := Fin n) (1/2) (fun R =>
                       ¬ RobustOrder ε k (level 3 d k) ((n:ℝ)^(γ*k)) R) ≤ 2/(n:ℝ)

end Ramsey.Unary
