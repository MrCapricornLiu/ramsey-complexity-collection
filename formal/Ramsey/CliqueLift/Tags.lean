module
public import Ramsey.CliqueLift.Prediction

/-! # Separating passive and active label ranges -/

@[expose] public section
noncomputable section
open scoped Classical BigOperators
open Function Finset Filter
namespace Ramsey.CliqueLift

variable {V : Type} {k q p B j D : ℕ} {U : Finset (Fin k)}
    {c : Fin k} {x y : Fin D × V}

namespace Blocks

variable (A : Blocks k q p B j D U V)

/-- Tag zero is reserved for passive vertices. The active range is the
entire child range shifted by one. -/
def tag (c : Fin k) (x : Fin D × V) : Fin (j+1+1) :=
  if c ∈ A.active x.1 then ((A.child x.1).tag c x.2).succ else 0

def old (c : Fin k) (x : Fin D × V) : Fin B := (A.child x.1).old c x.2

def label (c : Fin k) (x : Fin D × V) := (A.tag c x, A.old c x)

theorem outside (c : Fin k) (hc : c ∉ U) (x : Fin D × V) : A.tag c x = 0 := by
  have h : c ∉ A.active x.1 := fun u => hc (A.sub _ u)
  simp [tag,h]

def lower : Fin (j+1+1) → Fin (j+1) := Fin.cases 0 id

theorem lower_tag (c : Fin k) (x : Fin D × V) :
    lower (A.tag c x) = (A.child x.1).tag c x.2 := by
  by_cases h : c ∈ A.active x.1
  · simp [tag,h,lower]
  simp [tag,h,lower,(A.child x.1).outside c h x.2]

theorem active_iff (c : Fin k) (x : Fin D × V) : c ∈ A.active x.1 ↔ A.tag c x ≠ 0 := by
  by_cases h : c ∈ A.active x.1 <;> simp [tag,h,Fin.succ_ne_zero]

theorem agree (h : A.tag c x = A.tag c y) : c ∈ A.active x.1 ↔ c ∈ A.active y.1 := by
  rw [A.active_iff c x,A.active_iff c y,h]

theorem promote (hx : c ∈ A.active x.1) (hy : c ∈ A.active y.1)
    (h : (A.child x.1).label c x.2 = (A.child y.1).label c y.2) :
    A.label c x = A.label c y := by
  obtain ⟨h₁,h₂⟩ := Prod.mk.inj h
  simp [label,tag,old,hx,hy,h₁,h₂]

end Blocks

end Ramsey.CliqueLift
