module
public import Ramsey.Capacity.Branch
public import Ramsey.Capacity.Quotas

/-! # A recursive capacity bound for light prefix fibres -/

@[expose] public section
noncomputable section
open Finset MvPolynomial
open scoped Classical
namespace Ramsey.Capacity

open Plan
variable {m d R j W w n : ℕ} {F : Type} [Field F]

def work (m d R j W : ℕ) :=
  3*m + price d + 3*leaf d R*price d + 100*(j+10)*W

theorem work_base : 3*m ≤ work m d R j W := by unfold work; omega

theorem work_terminal :
    3*m+price d+2*W+3*leaf d R*price d ≤ work m d R R W := by
  have he : 2*W ≤ 100*(R+10)*W := Nat.mul_le_mul_right W (by omega)
  unfold work
  omega

theorem work_step (h : 3*w ≤ 2*W) :
    work m d R (j+1) w + W*turns j ≤ work m d R j W := by
  have ht := Nat.mul_le_mul_left (100*(j+1+10)) h
  have he : 100*(j+1+10)*w + W*turns j ≤ 100*(j+10)*W := by
    unfold turns
    nlinarith
  unfold work
  omega

theorem two_sides {α : Type} (T : Finset α) (f : α → Bool) :
    (T.filter fun x => f x = false).card + (T.filter fun x => f x = true).card = T.card := by
  simpa only [Bool.not_eq_false] using card_filter_add_card_filter_not (s:=T) (fun x => f x = false)

namespace Board
variable (B : Board m d F)

/-- At every level the two child capacities add exactly to the parent
capacity, while the larger child has at most two thirds of its weight. -/
theorem reduce (hd : 4*R+10 ≤ d) (u : Slot m d → Vert n) (ix : Fin n → Fin m)
    (j : ℕ) (hj : j ≤ R) (T : Finset (Slot m d))
    (hx : ∀ x, B.slot x ∈ T → u (B.slot x) = headBits ix x)
    (hlight : Thin T u (limit d R))
    (hs : T.card ≤ 49*2^d) (hp : B.HasPairs T (quota d R j)) :
    Cap B.prem (B.room T) (T.card-saving d R j) (work m d R j T.card) := by
  induction hj using Nat.decreasingInduction generalizing T with
  | self =>
    obtain ⟨J,hJ,nJ⟩ := hp
    have h := (savings (d:=d) (le_refl R)).trans nJ.ge
    rw [terminal] at h ⊢
    exact (B.savePairs T J hJ h).relax le_rfl work_terminal
  | of_succ j hj ih =>
    have hthin := hlight.mono (Subset.rfl : T ⊆ T)
      (show limit d R ≤ weight d R j from Nat.le_add_left _ _)
    obtain ⟨f,ht,hf⟩ := hp.branch u ix hx hthin (hs.trans (mass hd hj.le))
      (quota_pos hj.le) ((lightness hd hj.le).trans (by have := hp.bound; omega))
      (quota_step hd hj) (error_budget hd hj)
    let U (z : Bool) := T.filter fun x => f x = z
    let b (z : Bool) := (U z).card - saving d R (j+1)
    let k (z : Bool) := work m d R (j+1) (U z).card
    let K := max (k false) (k true)
    have hK : 2*m ≤ K :=
      (show 2*m ≤ 3*m by omega).trans (work_base.trans (le_max_left _ _))
    have cap (z : Bool) : Cap B.prem (B.room (U z)) (b z) K := by
      have hu : U z ⊆ T := filter_subset _ _
      have hc := ih (U z) (fun x h => hx _ (hu h))
        (hlight.mono hu le_rfl) ((card_le_card hu).trans hs) (hf z).2
      have he : k z ≤ K := by cases z; exact le_max_left _ _; exact le_max_right _ _
      exact hc.relax le_rfl he
    have cover (z : Bool) : saving d R (j+1) ≤ (U z).card := by
      have he : 2*quota d R (j+1) ≤ (U z).card := (hf z).2.bound
      have := savings (d:=d) (j:=j+1) hj
      omega
    have cap_sum : b false + b true + saving d R j = T.card := by
      have hc : (U false).card + (U true).card = T.card := two_sides _ _
      have := cover false
      have := cover true
      have := fork hd hj
      unfold b
      omega
    have pos : 0 < saving d R j := by unfold saving; positivity
    have hb := Nat.mul_le_mul_right (turns j)
      (show b false + b true + 1 ≤ T.card by omega)
    have hw (z : Bool) : k z + T.card*turns j ≤ work m d R j T.card := work_step (hf z).1
    have hK' : K + T.card*turns j ≤ work m d R j T.card := by
      have := hw false
      have := hw true
      unfold K
      omega
    exact (ht.cap hK (cap false) (cap true)).relax (by omega) (by omega)

end Board

end Ramsey.Capacity
