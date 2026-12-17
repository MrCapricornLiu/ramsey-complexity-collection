module
public import Ramsey.Capacity.Regions

/-! # Extracting the large matching and joining the two regions -/

@[expose] public section
noncomputable section
open Finset MvPolynomial
open scoped Classical
namespace Ramsey.Capacity

open Plan
variable {m d R n : ℕ} {F : Type} [Field F]

def start (m d R : ℕ) := work m d R 0 (49*2^d)
def total (m d R : ℕ) := start m d R + 56*2^d

theorem start_base : 3*m ≤ start m d R := work_base

theorem start_covers (T : Finset (Slot m d)) (hs : T.card ≤ 49*2^d) :
    3*m+price d+2*T.card ≤ start m d R := by
  unfold start work
  omega

namespace Board
variable (B : Board m d F) {T : Finset (Slot m d)}

theorem large (h : 10*2^d ≤ T.card) : 9*2^d ≤ T.toRight.card := by
  have h₁ : T.toLeft.card ≤ 2^d := (card_le_univ _).trans (by simp [Vert])
  have := card_toLeft_add_card_toRight (u:=T)
  omega

theorem reduceRoot (h : Fits d R) (u : Slot m d → Vert n) (ix : Fin n → Fin m)
    (hx : ∀ x, B.slot x ∈ T → u (B.slot x) = headBits ix x)
    (hlight : Thin T u (limit d R)) (hs : T.card ≤ 49*2^d)
    (hr : 9*2^d ≤ T.toRight.card) :
    Cap B.prem (B.room T) (T.card-2^(d-R)) (start m d R) := by
  have hq : quota d R 0 ≤ 4*2^d := by simpa using (quota_hi (d:=d) (R:=R) (j:=0))
  have he : Fintype.card (Vert d) = 2^d := by simp [Vert]
  have hp : B.HasPairs T (quota d R 0) := Pairing.make _ _ _ (by omega)
  have hc := B.reduce h.depth u ix 0 (Nat.zero_le R) T hx hlight hs hp
  have hw : work m d R 0 T.card ≤ start m d R := by unfold start work; omega
  exact hc.relax (by simp [saving]) hw

theorem inside (h : Fits d R) (ht : T ⊆ B.allSlots)
    (hp : T.toLeft.card*price d ≤ 6*2^d) (hs : T.card ≤ 49*2^d)
    (hr : 9*2^d ≤ T.toRight.card) :
    Cap B.prem (B.room T) (T.card-2^(d-R)) (start m d R+6*2^d) := by
  let U := (∅ : Finset (Vert d)).disjSum T.toRight
  let u : Slot m d → Vert m := Sum.elim (fun _ _ => false) id
  have hx (x : Vert m) (hx : B.slot x ∈ U) : u (B.slot x) = headBits id x := by
    by_cases he : x ∈ B.E
    · rw [slot,ite_eq_left he]
      rfl
    simp [slot,U,he] at hx
  have hlight : Thin U u (limit d R) := by
    intro a
    refine le_trans (b:=1) (card_le_one.mpr ?_) (by unfold limit; exact Nat.one_le_two_pow)
    intro x hx y hy
    obtain ⟨hx',hx''⟩ := mem_filter.mp hx
    obtain ⟨hy',hy''⟩ := mem_filter.mp hy
    cases x <;> cases y <;> simp [U] at hx' hy'
    exact congrArg Sum.inr (hx''.trans hy''.symm)
  have he : U.card = T.toRight.card := by simp [U]
  have hn := card_toLeft_add_card_toRight (u:=T)
  have hc := B.reduceRoot h u id hx hlight (by omega) (by simpa only [U,toRight_disjSum] using hr)
  have cov (x : Vert m) (hx : x ∈ T.toRight) : x ∈ B.room U := by
    have hxe : x ∈ B.E := by simpa [allSlots] using ht (mem_toRight.mp hx)
    rw [in_room,slot,ite_eq_left hxe]
    exact mem_toRight.mp (by simpa only [U,toRight_disjSum] using hx)
  have ht' := B.ordinaryFirst T hc start_base cov
  have small : 2^(d-R) ≤ 2^d := Nat.pow_le_pow_right (by decide) (by omega)
  exact ht'.relax (by omega) (by omega)


/-- Uniform bound for the intermediate range of slot counts. -/
theorem middle (h : Fits d R) (hl : 20*2^d ≤ B.allSlots.card)
    (hs : B.allSlots.card ≤ 49*2^d) :
    Cap B.prem Set.univ (B.allSlots.card-2^(d-R)) (total m d R) := by
  obtain ⟨U,V,hv,he,hu,cost,sep⟩ := B.regions h hs
  let K := start m d R+6*2^d
  have hk : 2*m ≤ K := by
    have := start_base (m:=m) (d:=d) (R:=R)
    unfold K
    omega
  have ht : K+(U.card+1)*1 ≤ total m d R := by
    have := Nat.one_le_two_pow (n:=d)
    unfold K total
    omega
  have small : 2^(d-R) ≤ 2^d := Nat.pow_le_pow_right (by decide) (by omega)
  have left := (B.slots U).relax le_rfl ((start_covers (R:=R) U (by omega)).trans
    (show start m d R ≤ K from Nat.le_add_right _ _))
  have right := (B.slots V).relax le_rfl ((start_covers (R:=R) V (by omega)).trans
    (show start m d R ≤ K from Nat.le_add_right _ _))
  by_cases ha : 10*2^d ≤ U.card
  · have saved := B.reduceRoot h B.key B.ix (fun x _ => B.key_slot x) hu (by omega) (large ha)
    have new := saved.relax le_rfl (show start m d R ≤ K from Nat.le_add_right _ _)
    exact (join new right hk sep).relax (by omega) (le_trans (by gcongr; exact Nat.sub_le _ _) ht)
  have saved := B.inside h hv cost (by omega) (large (by omega))
  exact (join left saved hk sep).relax (by omega) ht

end Board

end Ramsey.Capacity
