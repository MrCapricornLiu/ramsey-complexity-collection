module
public import Ramsey.Unary.Pairs

/-! # Robustness under adaptive edge deletions, with arbitrary edge additions -/
@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical
namespace Ramsey.Unary

variable {V : Type} [Fintype V]

/-- Cover the deleted unordered edges. There is no charge for adding edges.
Neither graph need be known before the proof is chosen. -/
def Loss (ε : ℝ) (R H : V → V → Prop) : Prop :=
  (∀ x y, H x y → H y x) ∧ (∀ x, ¬ H x x) ∧
    ∃ E : Finset (Finset V), (E.card:ℝ) ≤ (Fintype.card V:ℝ)^(2-ε) ∧
      (∀ A ∈ E, A.card = 2) ∧
      ∀ u v, R u v → ¬ H u v → ({u,v} : Finset V) ∈ E

def Robust [LinearOrder V] (ε : ℝ) (k q : ℕ) (s : ℝ) (R : V → V → Prop) : Prop :=
  ¬ hasClique R k ∧ ∀ H, Loss ε R H → LineBound H false k q s ∧ CountBound H k q s

def RobustOrder (ε : ℝ) (k q : ℕ) (s : ℝ) (R : V → V → Prop) : Prop :=
  ¬ hasClique R k ∧ ∀ H, Loss ε R H → ∀ (_ : LinearOrder V), LineBound H true k q s

def RobustGoal : Prop :=
  ∀ ε γ : ℝ, 0 < ε → ε ≤ 1 → 0 < γ → γ < 4/27 →
    Tendsto (fun m : ℕ =>
      let n : ℕ := 2^m
      let k := 3*m
      probability (V := Fin n) (1/2) (fun R =>
        ¬ Robust ε k (2*(m/3)) ((n:ℝ)^(γ*k)) R)) atTop (nhds 0)

def RobustRangeGoal : Prop :=
  ∀ α b c d ε : ℝ, 2 < α → 0 < b → 0 ≤ c → 0 < d → b+2*c+d < 1 → 2*c+d < ε → ε ≤ 1 →
  ∀ᶠ n : ℕ in atTop, ∀ k : ℕ, Large α d k → (k:ℝ) ≤ (n:ℝ)^c →
    probability (V := Fin n) (density α n k)
      (fun R => ¬ RobustOrder ε k (level α d k) (price α b d n k) R) ≤ 2/(n:ℝ)

end Ramsey.Unary
