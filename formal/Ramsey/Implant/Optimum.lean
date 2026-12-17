module
public import Ramsey.Implant.Budget

/-! # The least number of unordered edge changes, even without the regularity constraints -/

@[expose] public section
noncomputable section
open scoped Classical BigOperators
open Finset Function
namespace Ramsey.Implant

set_option synthInstance.maxSize 1024
variable {m a b : ℕ} (P : Positions m → Vert b → Vert m)
    (i : Positions m) (J : Finset (Positions m)) (z : Vert b) (g : RG m) (A : Finset (Vert b))


def common (x : Vert b) : Prop := ∀ j ∈ J, edge g (P j z) (P i x) = true

/-- Just the two requirements on the anchors and their common neighbourhood. -/
def requested : Prop :=
  MonoTuple g (fun j : J => P j z) true ∧ ∀ x, common P i J z g x ↔ x ∈ A

def missing : Finset (UpperPairs ↥J) :=
  univ.filter (fun q => edge g (P q.val.1 z) (P q.val.2 z) = false)

def additions : Finset (↥J × Vert b) :=
  univ.filter (fun q => q.2 ∈ A ∧ edge g (P q.1 z) (P i q.2) = false)

def deletions : Finset (Vert b) :=
  univ.filter (fun x => x ∉ A ∧ common P i J z g x)

def price : ℕ :=
  (missing P J z g).card + (additions P i J z g A).card + (deletions P i J z g A).card

def PriceGoal : Prop :=
  ∀ m b : ℕ, ∀ (P : Positions m → Vert b → Vert m), Injective (uncurry P) →
  ∀ (i : Positions m) (J : Finset (Positions m)), i ∉ J → J.Nonempty →
  ∀ (z : Vert b) (g : RG m) (A : Finset (Vert b)),
    IsLeast {n : ℕ | ∃ h, requested P i J z h A ∧ edgeCost g h n}
      (price P i J z g A) ∧
    price P i J z g A ≤ J.card.choose 2 + J.card*A.card +
      (univ.filter (common P i J z g)).card

/-- All cheapest graphs, including those from arbitrary optimizers, meet the
remaining constraints on a single event uniform in the requests. -/
def NearestGoal : Prop :=
  ∀ m a b : ℕ, 1024 ≤ b → m = 8*b →
  ∀ (e : Fin a ⊕ Fin b ≃ Fin m) (p : Positions m → Vert a), Injective p →
  ∀ (i : Positions m) (J : Finset (Positions m)), i ∉ J → J.card+1 = b/8 →
  ∀ z : Vert b,
    let P := embedLabel e p
    (𝔼 g : RG m, flag (¬ ∀ A : Finset (Vert b), ∀ h : RG m,
      requested P i J z h A → edgeCost g h (price P i J z g A) →
      (∀ x y, edge g x y ≠ edge h x y → CanEdit P i J z x y) ∧
      (¬ RamseyBad (Positions m) h) ∧
      (∀ (F : Type) [Field F], Tested F e p h ↔ Spectrum.Determines (rm F (b/32)) (A : Set (Vert b))))) ≤
        2*(1/2:ℝ)^m

end Ramsey.Implant
