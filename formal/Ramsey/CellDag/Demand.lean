module
public import Ramsey.CellDag.RankGoal
public import Ramsey.CellDag.Bands
public import Ramsey.Robust

/-! # Interpolation in neighbourhoods and the allowed exceptional centres -/

@[expose] public section
noncomputable section
open scoped Classical BigOperators
open Function Finset Filter
namespace Ramsey.CellDag

open Parity BinaryRamsey

variable {m : ℕ}

def neighbours (g : RG m) (c : Bool) (u : Vert m) : Finset (Vert m) :=
  univ.filter fun v => u ≠ v ∧ edge g u v = c

def common (g : RG m) (c : Bool) (T : Finset (Vert m)) :=
  univ.filter fun v => ∀ u ∈ T, v ∈ neighbours g c u

def exceptions (g : RG m) (c : Bool) (t : ℕ) :=
  univ.filter fun u => ¬ Density (half m) t 100 (neighbours g c u)

def ordinaryCap (m : ℕ) := 2^(2*roots m + roots m/100)
def rareCap (m : ℕ) := 2^(roots m + roots m/100)

structure RowsOk (g : RG m) : Prop where
  common : ∀ (c : Bool) (T : Finset (Vert m)), T.card = roots m →
    (Ramsey.CellDag.common g c T).card ≤ 2^(largeWidth m)
  moderate : ∀ c, (exceptions g c 81).card ≤ ordinaryCap m
  severe : ∀ c, (exceptions g c 65).card ≤ rareCap m

def RowsGoal : Prop :=
  ∀ᶠ m : ℕ in atTop,
    (𝔼 G : SimpleGraph (Vert m),
      flag (¬∀ (u : Equiv.Perm (Vert m)) (g : RG m), simple g = reindex u G → RowsOk g))
      ≤ 6 * (1/2:ℝ)^m

end Ramsey.CellDag
