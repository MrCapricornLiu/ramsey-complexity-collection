module
public import Ramsey.Slice.Words

/-! # Every term spends few factors on at least one coordinate -/

@[expose] public section
noncomputable section
open scoped Classical
open Function Finset Submodule Module
namespace Ramsey.Slice
open Parity (K)

variable {X A B J D : Type} [DecidableEq J] [Fintype J] [Fintype D] {r t : ℕ}

theorem light (h : Fintype.card D < Fintype.card J * (r+1)) (c : D → J) :
    ∃ j, (∑ i, if c i = j then 1 else (0:ℕ)) ≤ r := by
  by_contra! hn
  have he : (∑ j, ∑ i, if c i = j then 1 else (0:ℕ)) = Fintype.card D := by
    rw [sum_comm]
    simp
  apply h.not_ge
  rw [← he]
  exact le_trans (by simp : Fintype.card J * (r+1) ≤ ∑ _j : J, (r+1))
    (sum_le_sum (fun j _ => hn j))

variable [Fintype A] [Fintype B] {p : J → A → X → K} {q : J → B → X → K}
    {H : Arr J X K} {f : D → J → X → K}

def picked (f : D → J → X → K) (i : D) (j : J) : Arr J X K :=
  fun y => f i j (y j)

theorem one_term (hd : Fintype.card D < Fintype.card J * (r+1))
    (hh : ∀ j, H ∈ low (words (p j) t) j)
    (hf : ∀ i j, f i j ∈ words (q j) 1) (c : D → J) :
    H * (∏ i, picked f i (c i)) ∈ lows (pool p q t r) univ := by
  obtain ⟨j,hj⟩ := light hd c
  apply low_le_lows _ (mem_univ j)
  intro y
  let G (i : D) (x : X) := picked f i (c i) (update y j x)
  have he (i : D) : G i ∈ words (q j) (if c i = j then 1 else 0) := by
    by_cases e : c i = j
    · simp [G,picked,e,hf]
    simpa [G,picked,e,update_of_ne] using
      (constant (r:=0) (q j) (f i (c i) (y (c i))))
  have ht := words_mono hj (product (b:=G) univ _ fun i _ => he i)
  have hu := pool_mem (hh j y) ht
  simpa only [G,Pi.mul_def,Finset.prod_apply] using hu

theorem expand (hd : Fintype.card D < Fintype.card J * (r+1))
    (hh : ∀ j, H ∈ low (words (p j) t) j)
    (hf : ∀ i j, f i j ∈ words (q j) 1) :
    (fun y => H y * ∏ i, (1 + ∑ j, f i j (y j))) ∈ lows (pool p q t r) univ := by
  have hp : 0 < Fintype.card J := by
    by_contra! hz
    have := Nat.eq_zero_of_le_zero hz
    simp [this] at hd
  obtain ⟨j₀⟩ := Fintype.card_pos_iff.mp hp
  let F (i : D) (j : J) (x : X) := (if j₀ = j then 1 else 0) + f i j x
  have hF (i j) : F i j ∈ words (q j) 1 :=
    Submodule.add_mem _ (constant _ _) (hf _ _)
  have e : (fun y => H y * ∏ i, (1 + ∑ j, f i j (y j))) =
      H * (∏ i, ∑ j, picked F i j) := by
    funext y
    simp [Finset.prod_apply,Finset.sum_apply,picked,F,sum_add_distrib]
  rw [e,Fintype.prod_sum,mul_sum]
  exact Submodule.sum_mem _ fun c _ => one_term hd hh hF c

/-- The mask H may couple different coordinates. Only its individual
sections have to be low-degree functions of the first features. -/
theorem bound [Fintype X] (hd : Fintype.card D < Fintype.card J * (r+1))
    (hh : ∀ j, H ∈ low (words (p j) t) j)
    (hf : ∀ x : X, ∃ F : D → J → X → K, (∀ i j, F i j ∈ words (q j) 1) ∧
      ∀ y, diag x univ y = H y * ∏ i, (1 + ∑ j, F i j (y j))) :
    Fintype.card X ≤ Fintype.card J * ((sets A t).card * (sets B r).card) := by
  refine le_trans (diag_rank (U:=pool p q t r) (T:=(univ : Finset J)) ?_) (rank_pool p q t r)
  intro x
  obtain ⟨F,hF,he⟩ := hf x
  rw [funext he]
  exact expand hd hh hF

end Ramsey.Slice
