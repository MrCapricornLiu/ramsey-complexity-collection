module
public import Ramsey.CellTree.CellGoal

/-! # Hamming balls supply enough points of any given subset -/

@[expose] public section
noncomputable section
open Function Finset Filter Module
open scoped Classical BigOperators

namespace Ramsey.CellBasis
open Parity CellTree

variable {n d : ℕ}

abbrev Cube (n : ℕ) := Point (Fin n)

def changes (a x : Cube n) : Finset (Fin n) := univ.filter fun i => a i ≠ x i

@[simp] theorem mem_changes {a x : Cube n} {i : Fin n} :
    i ∈ changes a x ↔ a i ≠ x i := by simp [changes]

theorem card_changes (a x : Cube n) : (changes a x).card = hammingDist a x := rfl

def flip (a : Cube n) (S : Finset (Fin n)) : Cube n := fun i =>
  if i ∈ S then !(a i) else a i

theorem flip_changes (a x : Cube n) : flip a (changes a x) = x := by
  funext i
  cases ha : a i <;> cases hx : x i <;> simp [flip,ha,hx]

theorem changes_flip (a : Cube n) (S : Finset (Fin n)) : changes a (flip a S) = S := by
  ext i
  by_cases hi : i ∈ S <;> simp [flip,hi]

theorem changes_inj (a : Cube n) : Injective (changes a) :=
  LeftInverse.injective (flip_changes a)

theorem sphere_card (a : Cube n) (j : ℕ) :
    (univ.filter fun x => hammingDist a x = j).card = n.choose j := by
  have hc := card_powersetCard j (univ : Finset (Fin n))
  rw [card_univ,Fintype.card_fin] at hc
  rw [← hc]
  refine card_bij (fun x _ => changes a x) ?_ ?_ ?_
  · exact fun x hx => mem_powersetCard.mpr ⟨subset_univ _,(mem_filter.mp hx).2⟩
  · exact fun _ _ _ _ he => changes_inj a he
  · intro S hS
    have he : hammingDist a (flip a S) = j := by
      rw [← card_changes,changes_flip,(mem_powersetCard.mp hS).2]
    exact ⟨flip a S,mem_filter.mpr ⟨mem_univ _,he⟩,changes_flip a S⟩

theorem ball_card (a : Cube n) (d : ℕ) :
    (univ.filter fun x => hammingDist a x ≤ d).card = volume n d := by
  have he := sum_card_fiberwise_eq_card_filter univ (range (d+1)) (hammingDist a)
  simpa only [sphere_card,mem_range,Nat.lt_succ_iff,volume] using he.symm

theorem volume_pos (n d : ℕ) : 0 < volume n d := by
  let a : Cube n := fun _ => false
  rw [← ball_card a]
  exact card_pos.mpr ⟨a,mem_filter.mpr ⟨mem_univ _,by simp⟩⟩

theorem room (n d : ℕ) : 2^n ≤ volume n d * pieces n d :=
  (ceilDiv_le_iff_le_mul (volume_pos n d)).mp le_rfl

def slice (S : Finset (Cube n)) (d : ℕ) (a : Cube n) : Finset (Cube n) :=
  S.filter fun x => hammingDist a x ≤ d

theorem slice_sum (S : Finset (Cube n)) (d : ℕ) :
    ∑ a : Cube n, (slice S d a).card = S.card * volume n d := by
  unfold slice
  simp only [card_filter]
  rw [sum_comm]
  have he (x : Cube n) :
      ∑ a, (if hammingDist a x ≤ d then 1 else 0 : ℕ) = volume n d := by
    rw [← card_filter]
    simpa only [hammingDist_comm x] using ball_card x d
  simp [he]

/-- The average intersection size suffices for the desired number of pieces.
Writing the inequality as a product avoids all division in the proof. -/
theorem large_slice (S : Finset (Cube n)) (d : ℕ) :
    ∃ a, S.card ≤ (slice S d a).card * pieces n d := by
  have hsum : ∑ _a : Cube n, S.card ≤
      ∑ a : Cube n, (slice S d a).card * pieces n d := by
    rw [← sum_mul,slice_sum,sum_const,card_univ,smul_eq_mul]
    have hc : Fintype.card (Cube n) = 2^n := by simp [Cube,Point]
    rw [hc,mul_comm (2^n),mul_assoc]
    exact Nat.mul_le_mul_left _ (room n d)
  obtain ⟨a,_,ha⟩ := exists_le_of_sum_le univ_nonempty hsum
  exact ⟨a,ha⟩

end Ramsey.CellBasis
