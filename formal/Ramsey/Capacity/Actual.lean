module
public import Ramsey.Capacity.Estimate

/-! # The budget of genuinely changed prefixes in the original graph -/

@[expose] public section
noncomputable section
open Finset MvPolynomial
open scoped Classical
namespace Ramsey.Capacity

open Ramsey.Palette Ramsey.Palette.Maximum
variable {m L : ℕ}

/-- Coordinates of the nominal colour in the original numbering. -/
def digits (m : ℕ) : Fin (partBits m) → Fin m :=
  Fin.castLE ((Nat.log_le_self _ _).trans (Nat.div_le_self _ _))

/-- Only vertices whose part changes need to be listed as exceptions. -/
def changes (p : Names m) : Finset (Vert m) :=
  univ.filter fun x => headBits (digits m) (p x) ≠ headBits (digits m) x

theorem changes_subset (p : Names m) : changes p ⊆ p.support := by
  intro x hx
  exact Equiv.Perm.mem_support.mpr fun e => (mem_filter.mp hx).2 (congrArg _ e)

theorem scale_range (hm : 8 ≤ m) : 8*2^partBits m ≤ m ∧ m < 16*2^partBits m := by
  have h₁ := Nat.pow_log_le_self 2 (show m/8 ≠ 0 by omega)
  have h₂ := Nat.lt_pow_succ_log_self (by decide : 1 < 2) (m/8)
  rw [pow_succ] at h₂
  unfold partBits
  omega

/-- The collision premise is one of the actual graph inputs. -/
def fromNames (p : Names m) (h : (changes p).card < 2 * (2^partBits m)^2)
    (g : RG m) (hg : simple g = instanceGraph p) (F : Type) [Field F] :
    Board m (partBits m) F where
  prem := cliqueInputs (Positions m) F g
  ix := digits m
  hue := fun x => headBits (digits m) (p x)
  E := changes p
  small := by
    rw [pow_succ',mul_comm 2 (partBits m),pow_mul]
    exact h
  agree := by
    intro x hx
    exact by_contra fun e => hx (mem_filter.mpr ⟨mem_univ x,e⟩)
  bad := by
    intro x y he i j hij
    refine ⟨i,j,hij,x,y,Bool.eq_false_iff.mpr ?_,rfl⟩
    intro e
    have ht := (simple_adj g x y).mpr e
    rw [hg] at ht
    exact ht he

/-- Arbitrary field, any graph representation, and an upper bound on
the number of changed prefixes. -/
theorem upper (hm : 8 ≤ m) (hL : L < 2*(2^partBits m)^2)
    (p : Names m) (hp : (changes p).card ≤ L)
    (g : RG m) (hg : simple g = instanceGraph p) (F : Type) [Field F] :
    PC (cliqueInputs (Positions m) F g) (2^21 * rate m L) 1 := by
  let B := fromNames p (hp.trans_lt hL) g hg F
  obtain ⟨lo,hi⟩ := scale_range hm
  have ht : B.allSlots.card + 1 ≤ 3*m + excess m L := by
    rw [B.all_card]
    change 2^partBits m + (changes p).card + 1 ≤ 3*m + excess m L
    unfold excess
    omega
  exact B.refute lo hi ht

theorem actual (hm : 8 ≤ m) (p : Names m) (h : (changes p).card < 2*(2^partBits m)^2)
    (g : RG m) (hg : simple g = instanceGraph p) (F : Type) [Field F] :
    PC (cliqueInputs (Positions m) F g) (2^21 * rate m (changes p).card) 1 :=
  upper hm h p le_rfl g hg F

end Ramsey.Capacity
