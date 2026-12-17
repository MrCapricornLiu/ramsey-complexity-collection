module
public import Ramsey.Unary.Model

/-! # The sharp neighborhood threshold for descent -/
@[expose] public section
noncomputable section
open Finset
namespace Ramsey.Unary

/-- With q+1 rows, the complete graph on 2q labels has all the
neighborhoods through 2q-1, and descent already fails. -/
def SharpGoal : Prop :=
  ∀ (ι V F : Type) [DecidableEq ι] [Fintype ι] [Fintype V] [Nonempty V]
    [Field F] (q : ℕ), 1 ≤ q → q < Fintype.card ι → Fintype.card V = 2*q →
    let G := grid (fun v u : V => v ≠ u) (fun (_ : ι) _ => True)
    let U := base V F
    Extend (fun v u : V => v ≠ u) (fun (_ : ι) _ => True) (2*q-1) ∧
    (¬ idealSpace U G (q+1) ⊓ widthSpace U q ≤ idealSpace U G q) ∧
    ∀ (S : Finset ι) (i : ι), S.card = q+1 → i ∈ S →
      ¬ Detects U G S i (S.erase i)

end Ramsey.Unary
