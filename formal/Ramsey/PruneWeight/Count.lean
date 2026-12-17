module
public import Ramsey.PruneWeight.Crossing

/-! # Counting positive layers and possible matching pairs -/

@[expose] public section
noncomputable section
open Function Finset Filter
open scoped Classical BigOperators

namespace Ramsey.PruneWeight
open Signed Prune

variable {r t : ℕ}

def small (r t : ℕ) : Family r :=
  univ.filter fun M : Finset (Edge r) => M.card ≤ t

theorem mem_small {M : Finset (Edge r)} : M ∈ small r t ↔ M.card ≤ t := by
  simp [small]

theorem card_small (r t : ℕ) : (small r t).card ≤ (r^2+1)^t := by
  induction t with
  | zero =>
    have he : small r 0 = {∅} := by
      ext M
      simp [mem_small]
    simp [he]
  | succ t ih =>
    let addOne (M : Finset (Edge r)) := insert M (univ.image fun e : Edge r => insert e M)
    have hcount (M : Finset (Edge r)) : (addOne M).card ≤ r^2+1 := by
      refine (card_insert_le _ _).trans (Nat.add_le_add_right ?_ _)
      exact card_image_le.trans (by simp [Edge,pow_two])
    have hs : small r (t+1) ⊆ (small r t).biUnion addOne := by
      intro M hM
      apply mem_biUnion.mpr
      rcases M.eq_empty_or_nonempty with rfl|hne
      · exact ⟨∅,mem_small.mpr (by simp),mem_insert_self _ _⟩
      obtain ⟨e,he⟩ := hne
      have hc := mem_small.mp hM
      have hm : (M.erase e).card ≤ t := by rw [card_erase_of_mem he]; omega
      refine ⟨M.erase e,mem_small.mpr hm,mem_insert_of_mem (mem_image.mpr ?_)⟩
      exact ⟨e,mem_univ _,insert_erase he⟩
    calc
      _ ≤ _ := card_le_card hs
      _ ≤ _ := card_biUnion_le
      _ ≤ ∑ _ ∈ small r t, (r^2+1) := sum_le_sum fun M _ => hcount M
      _ ≤ _ := by rw [sum_const,smul_eq_mul,pow_succ]; exact Nat.mul_le_mul_right _ ih

theorem positions_le (hr : r ≤ 2^t) : r^2 ≤ 2^(2*t) := by
  rw [mul_comm,pow_mul]
  exact Nat.pow_le_pow_left hr _

theorem level_count (hr : r ≤ 2^t) (j : ℕ) :
    ((edges r).powersetCard j).card ≤ 2^(2*t*j) := by
  have he : (edges r).card ≤ r^2 := by simpa [Edge,pow_two] using card_le_univ (edges r)
  rw [card_powersetCard,pow_mul]
  exact (Nat.choose_le_pow _ _).trans (Nat.pow_le_pow_left (he.trans (positions_le hr)) _)

def keys (r t : ℕ) := small r t ×ˢ small r (2*t+1)

theorem pair_count (ht : 8 ≤ t) (hr : r ≤ 2^t) : (keys r t).card ≤ 2^(12*t^2) := by
  have h₁ : r^2 + 1 ≤ 2^(2*t+1) := by
    have h₀ : 0 < 2^(2*t) := by positivity
    rw [pow_succ (2:ℕ) (2*t)]
    have := positions_le hr
    omega
  have h₂ : (2*t+1)*(t+(2*t+1)) ≤ 12*t^2 := by nlinarith
  rw [keys,card_product]
  calc
    _ ≤ (r^2+1)^t * (r^2+1)^(2*t+1) := Nat.mul_le_mul (card_small _ _) (card_small _ _)
    _ ≤ _ := by
      rw [← pow_add]
      exact (Nat.pow_le_pow_left h₁ _).trans
        (by rw [← pow_mul]; exact Nat.pow_le_pow_right (by decide) h₂)

theorem boundary_key {e : Edge r} (he : e ∈ edges r) :
    ∀ G ∈ boundary t e, matchPair e G ∈ keys r t := by
  intro G hG
  have hm := ((mem_boundary he).mp hG).2.1
  have hn := (switched_size e G).trans (Nat.add_le_add_right (Nat.mul_le_mul_left _ hm) _)
  exact mem_product.mpr ⟨mem_small.mpr hm,mem_small.mpr hn⟩

end Ramsey.PruneWeight
