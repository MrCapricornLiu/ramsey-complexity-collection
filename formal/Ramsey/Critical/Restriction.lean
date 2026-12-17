module
public import Ramsey.Critical.Quadratic

/-! # Exact number of tests on the collision restriction

Tests come from the span of the falsity indicators of all inputs of
the given binary Ramsey formula. Coverage is required only on the
stated fillings using a fixed homogeneous set and a distinguished
vertex. The cost counts distinct tests, not products in a proof.
-/

@[expose] public section
noncomputable section
open scoped Classical
open Submodule Finset BinaryRamsey
namespace Ramsey.Critical
open Parity (K Func Point)

variable {m : ℕ}

def OnBall (R : Finset (Vert m)) (v : Vert m) (c : Bool)
    (T : Finset (Func (Variable m))) : Prop :=
  ∀ (z : Point (Positions m)) (x : Positions m → Vert m),
    Pattern R v z x → hammingDist (fun _ => true) z < R.card →
      ∃ f ∈ T, f (chooseBranch c x) ≠ 0

def RestrictionCosts (g : RG m) (R : Finset (Vert m)) (v : Vert m) (c : Bool) : Set ℕ :=
  {d | ∃ T : Finset (Func (Variable m)), T.card = d ∧
    (∀ f ∈ T, f ∈ span K (Core.inputs (Core.signed g))) ∧ OnBall R v c T}

def RestrictionGoal : Prop :=
  ∀ (m : ℕ) (g : RG m) (R : Finset (Vert m)) (v : Vert m) (c : Bool),
    HSet g R c → v ∈ R → R.card < 3*m →
      IsLeast (RestrictionCosts g R v c) ((R.card + 1) / 2)

end Ramsey.Critical
