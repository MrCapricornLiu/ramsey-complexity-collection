module
public import Ramsey.Capacity.Recursion
public import Ramsey.Capacity.Pocket

/-! # Isolating a light region and a small set of ordinary prefixes -/

@[expose] public section
noncomputable section
open Finset MvPolynomial
open scoped Classical
namespace Ramsey.Capacity

variable {m d R : ℕ} {F : Type} [Field F]
namespace Plan

def Fits (d R : ℕ) := 2^18 * 4^R ≤ d

theorem Fits.depth (h : Fits d R) : 4*R+10 ≤ d := by
  have hp : R < 4^R := Nat.lt_two_pow_self.trans_le (Nat.pow_le_pow_left (by decide) R)
  unfold Fits at h
  omega

theorem Fits.count (h : Fits d R) (a : ℕ) (ha : a * limit d R ≤ 49 * 2^d) :
    4*a ≤ d := by
  have hd := h.depth
  have eq : 1024*4^R*limit d R = 2^d := by
    unfold limit
    rw [show 1024 = 2^10 by decide,show 4 = 2^2 by decide,← pow_mul,← pow_add,← pow_add]
    congr 1
    omega
  rw [← eq,← mul_assoc] at ha
  have := Nat.le_of_mul_le_mul_right ha (by unfold limit; positivity)
  unfold Fits at h
  omega

theorem ordinary_cost (a w : ℕ) (ha : 4*a ≤ d) (hw : w ≤ 2^a) :
    w*price d ≤ 6*2^d := by
  have h : price d ≤ 6*2^(d-a) := by
    have := Nat.lt_two_pow_self (n:=d-a)
    unfold price
    omega
  calc
    _ ≤ 2^a*(6*2^(d-a)) := Nat.mul_le_mul hw h
    _ = 6*(2^(d-a)*2^a) := by ring
    _ = _ := by rw [Nat.pow_sub_mul_pow _ (by omega)]

end Plan
open Plan

namespace Board
variable (B : Board m d F)

theorem regions (h : Fits d R) (hs : B.allSlots.card ≤ 49*2^d) :
    ∃ U V : Finset (Slot m d), V ⊆ B.allSlots ∧ U.card+V.card = B.allSlots.card ∧
      Thin U B.key (limit d R) ∧ V.toLeft.card*price d ≤ 6*2^d ∧
      ∀ x ∈ (Set.univ : Set (Vert m)), x ∉ B.room V →
        ∃ f : Vert m → F, Local f 1 ∧ f x ≠ 0 ∧
          ∀ y ∈ (Set.univ : Set (Vert m)), f y ≠ 0 → y ∈ B.room U := by
  let T := B.allSlots
  let H := univ.filter fun a : Vert d => limit d R < (T.filter fun x => B.key x = a).card
  have hh : H.card * limit d R ≤ 49*2^d := by
    calc
      _ = ∑ _a ∈ H, limit d R := by simp
      _ ≤ ∑ a ∈ H, (T.filter fun x => B.key x = a).card :=
        sum_le_sum fun _ ha => (mem_filter.mp ha).2.le
      _ ≤ _ := by rw [sum_card_fiberwise_eq_card_filter]; exact (card_filter_le _ _).trans hs
  obtain ⟨P,hp,hn,sep⟩ := pocket F B.ix H
  let U := T.filter fun x => B.key x ∉ P
  let V := T.filter fun x => B.key x ∈ P
  have hv : V.toLeft ⊆ P := fun a ha => (mem_filter.mp (mem_toLeft.mp ha)).2
  have cost := ordinary_cost _ _ (h.count _ hh) ((card_le_card hv).trans hn)
  refine ⟨U,V,filter_subset _ _,?_,?_,cost,?_⟩
  · rw [add_comm]
    exact card_filter_add_card_filter_not (s:=T) _
  · intro a
    by_cases ha : a ∈ P
    · have he : (U.filter fun x => B.key x = a) = ∅ := by
        apply eq_empty_of_forall_notMem
        intro x hx
        obtain ⟨hx',e⟩ := mem_filter.mp hx
        exact (mem_filter.mp hx').2 (e.symm ▸ ha)
      rw [he,card_empty]
      exact Nat.zero_le _
    have hH : (T.filter fun x => B.key x = a).card ≤ limit d R := by
      by_contra! h'
      exact ha (hp (mem_filter.mpr ⟨mem_univ _,h'⟩))
    exact (card_le_card (filter_subset_filter _ (filter_subset _ _))).trans hH
  have all (x : Vert m) : B.slot x ∈ T := by
    change x ∈ B.room B.allSlots
    rw [B.full]
    trivial
  intro x _ hx
  have he : headBits B.ix x ∉ P := by
    intro ex
    exact hx (mem_filter.mpr ⟨all x,by rw [B.key_slot]; exact ex⟩)
  obtain ⟨f,hf,hx',hy⟩ := sep x he
  exact ⟨f,hf,hx',fun y _ ey => mem_filter.mpr ⟨all y,by rw [B.key_slot]; exact hy _ ey⟩⟩

end Board

end Ramsey.Capacity
