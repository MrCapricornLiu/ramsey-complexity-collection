module
public import Ramsey.Local.Sharp

/-! # Local certificates under a common adversarial vertex encoding

The challenge concerns scalar tests over the binary field on a pair of
names. The first event is universal over encodings. In the second, the
same encoding must witness both extremes and both selector values.
-/

@[expose] public section
noncomputable section
open scoped Classical BigOperators
open BinaryRamsey MvPolynomial
namespace Ramsey.Window
open Local (Pair Point Bad NoLocal Pieces)
open Parity (K)

def bits (m : ℕ) : ℕ := Nat.log 2 m

variable {m : ℕ}

/-- The indicator of a nonempty zero set is one plus its equation. -/
def Cert (g : RG m) (c : Bool) (z : Point m) (d : ℕ) : Prop :=
  ∃ P : MvPolynomial (Pair m) K, P.totalDegree ≤ d ∧ booleanEval P z = 1 ∧
    ∀ w, booleanEval P w = 1 → Bad g c w

def Ends (g : RG m) : Prop :=
  ∀ c : Bool, ∃ z w : Point m, Local.left z ≠ Local.right z ∧
    Local.left w ≠ Local.right w ∧ Bad g c z ∧ Bad g c w ∧
    Cert g c z (m - bits m + 4) ∧
    ∀ d, Cert g c w d → m + bits m ≤ d + 4

def Both (G : SimpleGraph (Vert m)) : Prop :=
  ∃ u : Equiv.Perm (Vert m), ∀ g : RG m, simple g = reindex u G → Ends g

def Uniform (G : SimpleGraph (Vert m)) : Prop :=
  let t := bits m + 2
  ∀ u : Equiv.Perm (Vert m), Unsat (reindex u G) ∧
    ∀ g : RG m, simple g = reindex u G →
    NoLocal g (m-t) ∧ Pieces g (m+t) ∧
    ∃ n, n+1 ≤ 2 * Fintype.card (ClauseIndex m) ∧
      Local.ClauseTree (ramseyInputs (Positions m) K g) (m+t) ∅ n ∧
      Nonempty (ResPC (ramseyInputs (Positions m) K g) (m+t) n) ∧
      ∃ π : Parity.ProductProof (Parity.leaf (Positions m) g) (m+t) n,
        π.used.card ≤ Fintype.card (ClauseIndex m)

def Goal : Prop :=
  ∀ᶠ m : ℕ in Filter.atTop,
    (𝔼 G : SimpleGraph (Vert m), flag (¬ (Uniform G ∧ Both G))) ≤ 3 * (1/2:ℝ)^m

end Ramsey.Window
