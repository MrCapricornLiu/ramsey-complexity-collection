module
public import Ramsey.CellBasis.Optimal

/-! # Ranks of punctured Reed–Muller codes -/

@[expose] public section
noncomputable section
open scoped Classical BigOperators
open Function Finset Filter
namespace Ramsey.CellDag

open Parity CellTree

def rk {n : ℕ} (d : ℕ) (T : Finset (Vert n)) :=
  CellBasis.dim K (CellBasis.evalAt d) T

def Interp {n : ℕ} (d : ℕ) (T : Finset (Vert n)) : Prop :=
  ∀ x ∈ T, ∃ f ∈ V (Fin n) d, ∀ y ∈ T, f y = if y = x then 1 else 0

def Density {n : ℕ} (d t L : ℕ) (S : Finset (Vert n)) :=
  ∀ T ⊆ S, t*T.card ≤ L*rk d T

def FractionalGoal : Prop :=
  ∀ (n d t L : ℕ) (S : Finset (Vert n)), t ≤ L → 0 < L → Density d t L S →
    ∃ I : Fin L → Finset (Vert n), (∀ j, I j ⊆ S ∧ Interp d (I j)) ∧
      ∀ x ∈ S, t ≤ (univ.filter fun j => x ∈ I j).card

def RankGoal : Prop :=
  ∀ (n d s : ℕ) (T : Finset (Vert n)), T.card ≤ 2^s →
    volume s d * T.card ≤ 2^s * rk d T

def RatioGoal : Prop :=
  ∀ (n d e : ℕ) (T : Finset (Vert n)), d ≤ e →
    volume n d * rk e T ≤ volume n e * rk d T

end Ramsey.CellDag
