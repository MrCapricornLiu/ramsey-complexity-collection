module
public import Ramsey.Sparse.Result
public import Ramsey.Scale.Challenge
public import Ramsey.CubeUpper

/-! # The common prefix and all main finite proof bounds in one event -/

@[expose] public section
noncomputable section
open scoped Classical BigOperators
open Ramsey Ramsey.Simultaneous
namespace BinaryRamsey

set_option synthInstance.maxSize 1024

def WithPrefix {m a b : ℕ} (e : Fin a ⊕ Fin b ≃ Fin m)
    (G : SimpleGraph (Vertex m)) : Prop :=
  Common e G ∧ Combined G ∧
  ∀ g : RG m, simple g = G → ∀ (F : Type) [Field F], ∀ d : ℕ, 1 ≤ d →
    ∃ n, n+1 = 2 * 2^(3*m*m+1) ∧ Nonempty (ResPC (ramseyInputs (Positions m) F g) d n)

def JointPrefixGoal : Prop :=
  ∀ m : ℕ, 2^23 ≤ m → ∀ e : Fin (m-m/8) ⊕ Fin (m/8) ≃ Fin m,
    (𝔼 G : SimpleGraph (Vertex m), flag (¬ ∀ u : Equiv.Perm (Vertex m),
      WithPrefix e (reindex u G))) ≤ 2*(1/2:ℝ)^m

end BinaryRamsey
