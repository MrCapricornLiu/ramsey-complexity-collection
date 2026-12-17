module
public import Ramsey.Unary.Targets

/-! # Covering complete subgraphs with charged sets -/
@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical
namespace Ramsey.Unary
namespace Pairs

variable {V : Type}

def complete (R : V → V → Prop) (S : Finset V) : Prop :=
  ∀ v ∈ S, ∀ u ∈ S, v ≠ u → R v u

def cliques [Fintype V] (R : V → V → Prop) (h : ℕ) : Finset (Finset V) :=
  (powersetCard h univ).filter (complete R)

def collision (Q : Finset (Finset V)) (t : ℕ) : ℝ :=
  ∑ A ∈ Q, ∑ B ∈ Q, flag (t ≤ (A ∩ B).card)

def Meets (Q C : Finset (Finset V)) (q : ℕ) : Prop :=
  ∀ A ∈ Q, ∃ W ∈ C, W.card = q ∧ W ⊆ A

def CliqueGoal : Prop :=
  ∀ (V : Type) [Fintype V] [Nonempty V] [LinearOrder V] (R : V → V → Prop) (k q h : ℕ),
    (∀ x y, R x y → R y x) → (∀ v, ¬ R v v) → 2 ≤ q → 2*q-1 ≤ h →
    ∀ (F : Type) [Field F] (n : ℕ) (f : Sequence (Fin k) F R false n),
      Meets (cliques R h) (f.charged q) q ∧
      ((cliques R h).card:ℝ)^2 ≤ (f.charged q).card * collision (cliques R h) q

def MomentGoal : Prop :=
  ∀ γ : ℝ, 0 < γ → γ < 4/27 →
    Tendsto (fun m : ℕ =>
      let n : ℕ := 2^m
      let k := 3*m
      probability (V := Fin n) (1/2) (fun R =>
        ¬ Plain k (2*(m/3)) ((n:ℝ)^(γ*k)) R)) atTop (nhds 0)

end Pairs
end Ramsey.Unary
