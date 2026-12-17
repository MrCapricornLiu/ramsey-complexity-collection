module
public import Ramsey.TreeProfile.Goal

/-! # Disjoint simultaneous transpositions -/

@[expose] public section
noncomputable section
open Function Finset Filter BinaryRamsey
open Ramsey.Palette Ramsey.Palette.Maximum
open scoped Classical BigOperators

namespace Ramsey.TreeProfile

variable {I A : Type} {x y : I → A}

def partner (x y : I → A) (a : A) : A :=
  if h : ∃ i, x i = a then y h.choose else
  if g : ∃ i, y i = a then x g.choose else a

theorem partner_left (hx : Injective x) (y : I → A) (i : I) :
    partner x y (x i) = y i := by
  unfold partner
  split_ifs with h
  · exact congrArg y (hx h.choose_spec)
  · exact (h ⟨i,rfl⟩).elim
  · exact (h ⟨i,rfl⟩).elim

theorem partner_right (hy : Injective y) (hd : ∀ i j, x i ≠ y j) (i : I) :
    partner x y (y i) = x i := by
  unfold partner
  split_ifs with h g
  · exact (hd _ _ h.choose_spec).elim
  · exact congrArg x (hy g.choose_spec)
  · exact (g ⟨i,rfl⟩).elim

theorem partner_twice (hx : Injective x) (hy : Injective y) (hd : ∀ i j, x i ≠ y j) :
    Involutive (partner x y) := by
  intro a
  by_cases h : ∃ i, x i = a
  · obtain ⟨i,rfl⟩ := h
    rw [partner_left hx,partner_right hy hd]
  by_cases g : ∃ i, y i = a
  · obtain ⟨i,rfl⟩ := g
    rw [partner_right hy hd,partner_left hx]
  simp [partner,h,g]

def pairing (hx : Injective x) (hy : Injective y) (hd : ∀ i j, x i ≠ y j) :
    Equiv.Perm A :=
  Involutive.toPerm (partner x y) (partner_twice hx hy hd)

theorem pairing_left (hx : Injective x) (hy : Injective y) (hd : ∀ i j, x i ≠ y j) (i : I) :
    pairing hx hy hd (x i) = y i := partner_left hx y i

theorem pairing_support_le [DecidableEq A] [Fintype A] [Fintype I] (hx : Injective x) (hy : Injective y)
    (hd : ∀ i j, x i ≠ y j) :
    (pairing hx hy hd).support.card ≤ 2 * Fintype.card I := by
  have hs : (pairing hx hy hd).support ⊆ univ.image x ∪ univ.image y := by
    intro a ha
    by_cases h : ∃ i, x i = a
    · obtain ⟨i,rfl⟩ := h
      exact mem_union_left _ (mem_image_of_mem _ (mem_univ _))
    by_cases g : ∃ i, y i = a
    · obtain ⟨i,rfl⟩ := g
      exact mem_union_right _ (mem_image_of_mem _ (mem_univ _))
    exact ((Equiv.Perm.mem_support.mp ha) (show partner x y a = a by simp [partner,h,g])).elim
  refine (card_le_card hs).trans ((card_union_le _ _).trans ?_)
  rw [two_mul,← card_univ]
  exact Nat.add_le_add card_image_le card_image_le

end Ramsey.TreeProfile
