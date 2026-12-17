module
public import Ramsey.CellDag.Cover
public import Ramsey.CellDag.Goal

/-! # A cost envelope for grid lookup and exceptional centres -/

@[expose] public section
noncomputable section
open scoped Classical BigOperators
open Function Finset Filter
namespace Ramsey.CellDag

def segments (m w : ℕ) := m / (100*w) + 1
def nodes (w : ℕ) := 2^(10002*(300*w+1))
def tests (m : ℕ) := 1024*(m+1)^4
def grid (m w p : ℕ) :=
  choices w p ^ segments m w * (tests m + segments m w * nodes w)
def budget (m w : ℕ) :=
  2^(8*(roots m+1)) * tests m *
    ((2^m+1) * (grid m w 1+1) +
      (ordinaryCap m+1) * (grid m w 2+1) +
      (rareCap m+1) ^ roots m * (grid m w 1+1))

def PriceGoal : Prop :=
  ∀ w : ℕ, 0 < w → ∀ᶠ m : ℕ in atTop, budget m w + 1 ≤ (2^m)^2

end Ramsey.CellDag
