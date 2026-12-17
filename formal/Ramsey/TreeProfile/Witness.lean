module
public import Ramsey.TreeProfile.Restricted
public import Ramsey.TreeProfile.Swap

/-! # A small-support involution hiding a one-hot clique -/

@[expose] public section
noncomputable section
open Function Finset Filter BinaryRamsey
open Ramsey.Palette Ramsey.Palette.Maximum
open scoped Classical BigOperators

namespace Ramsey.TreeProfile

variable {m h d L : ℕ}

def unitName (m d : ℕ) (q : Hole h) : Vert m := fun r => decide (r.val = d + q.val)

def prefixName (m : ℕ) (e : Hole h → Vert d) (q : Hole h) : Vert m :=
  fun r => if hr : r.val < d then e q ⟨r.val,hr⟩ else false

theorem prefixName_read (hd : d ≤ m) (e : Hole h → Vert d) (q : Hole h) :
    (fun r => prefixName m e q (Fin.castLE hd r)) = e q := by
  funext r
  simp [prefixName]

theorem prefixName_inj (hd : d ≤ m) {e : Hole h → Vert d} (he : Injective e) :
    Injective (prefixName m e) := by
  intro p q eq
  apply he
  rw [← prefixName_read hd e p,← prefixName_read hd e q,eq]

theorem unitName_single (r : Fin m) (p q : Hole h) (hp : unitName m d p r = true)
    (hq : unitName m d q r = true) : p = q := by
  simp [unitName] at hp hq
  exact Fin.ext (Nat.add_left_cancel (hp.symm.trans hq))

theorem unitName_inj (hfit : d + 3*h ≤ m) :
    Injective (unitName (h := h) m d) := by
  intro p q he
  let r : Fin m := ⟨d+p.val,by have := p.isLt; omega⟩
  have hp : unitName m d p r = true := by simp [unitName,r]
  exact unitName_single r p q hp (he ▸ hp)

theorem unitName_disjoint (hfit : d + 3*h ≤ m) (e : Hole h → Vert d) (p q : Hole h) :
    unitName m d p ≠ prefixName m e q := by
  intro he
  let r : Fin m := ⟨d+p.val,by have := p.isLt; omega⟩
  have hv := congrFun he r
  simp [unitName,prefixName,r] at hv

theorem part_window (hm : 8 ≤ m) :
    8 * 2^partBits m ≤ m ∧ m < 16 * 2^partBits m ∧ partBits m < 2^partBits m := by
  have lo := Nat.pow_log_le_self 2 (show m/8 ≠ 0 by omega)
  have hi := Nat.lt_pow_succ_log_self (show 1 < 2 by decide) (m/8)
  rw [pow_succ] at hi
  exact ⟨by unfold partBits; omega,by unfold partBits; omega,Nat.lt_two_pow_self⟩

theorem oneHot_instance (hm : 8 ≤ m) (hsize : 3*h ≤ 2^partBits m) :
    ∃ p : Names m, Involutive p ∧ p.support.card ≤ 6*h ∧
      OneHot (instanceGraph p) (unitName (h := h) m (partBits m)) := by
  obtain ⟨hlo,_,hd⟩ := part_window hm
  have hfit : partBits m + 3*h ≤ m := by omega
  have room : partBits m ≤ m := by omega
  have hc : Fintype.card (Hole h) ≤ Fintype.card (Vert (partBits m)) := by
    simpa [Hole,Vert] using hsize
  obtain ⟨e⟩ := Embedding.nonempty_of_card_le hc
  have hx := unitName_inj hfit
  have hy := prefixName_inj room e.injective
  have hxy := unitName_disjoint hfit e
  let p := pairing hx hy hxy
  refine ⟨p,partner_twice hx hy hxy,?_,?_,fun r u v => unitName_single r u v⟩
  · refine (pairing_support_le hx hy hxy).trans ?_
    simp [Hole]
    omega
  · intro u v huv
    change (fun r => p (unitName m (partBits m) u) (Fin.castLE room r)) ≠
      (fun r => p (unitName m (partBits m) v) (Fin.castLE room r))
    unfold p
    rw [pairing_left,pairing_left,prefixName_read room,prefixName_read room]
    exact fun he => huv (e.injective he)

/-- The support cost is two names for each of the 3h possible values.
The diagonal lower bound holds for this same involution. -/
theorem tree_witness (hm : 8 ≤ m) (L : ℕ) :
    let h := min L (2^partBits m) / 6
    ∃ p : Names m, Involutive p ∧ p.support.card ≤ L ∧
      ∀ n ∈ costs p, 2^m ≤ n ∧ h^h ≤ n := by
  intro h
  have hl : 6*h ≤ L := (Nat.mul_div_le _ _).trans (min_le_left _ _)
  have hc : 6*h ≤ 2^partBits m := (Nat.mul_div_le _ _).trans (min_le_right _ _)
  obtain ⟨p,hinv,hs,hx⟩ := oneHot_instance hm (show 3*h ≤ _ by omega)
  refine ⟨p,hinv,hs.trans hl,?_⟩
  rintro n ⟨d,tree⟩
  refine ⟨diagonal_bound tree,?_⟩
  by_cases hh : 0 < h
  · have hlo := (part_window hm).1
    exact hx.size hh (by omega) tree
  · rw [show h = 0 by omega,pow_zero]
    exact size_positive tree

end Ramsey.TreeProfile
