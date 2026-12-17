module
public import Ramsey.Window.Weights

/-! # Real weights in the predictor argument, including the larger cutoff -/

@[expose] public section
noncomputable section
open scoped Classical BigOperators
open Finset
namespace Ramsey.Window.Weighted
open Channel (K)
open Parity (Point Func V)

def err {I : Type} [Fintype I] (w : Point I → ℝ) (f g : Func I) : ℝ :=
  ∑ x, if g x = f x then 0 else w x

def Goal : Prop :=
  ∀ (m : ℕ), 1024 ≤ m → ∀ (I : Type) [Fintype I] [DecidableEq I],
    Fintype.card I = 2*m → ∀ r, r ≤ m →
      let A := light (rm (β:=I) K r) (2*(2^m*m^4)+2^m)
      A.ncard ≤ 2^(2^m/8) ∧
      ∀ f ∈ A, ∀ w : Point I → ℝ, (∀ x, 0 ≤ w x) →
        ∃ g ∈ V I (m/16), 16 * err w f g ≤ ∑ x, w x

end Ramsey.Window.Weighted
