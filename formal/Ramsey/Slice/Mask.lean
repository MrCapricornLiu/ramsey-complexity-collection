module
public import Ramsey.Slice.Expand

/-! # The clique indicator as a product of linear sections -/

@[expose] public section
noncomputable section
open scoped Classical
open Function Finset
namespace Ramsey.Slice
open Parity (K)

variable {J X A : Type} [Fintype J] [DecidableEq J]

abbrev Rel (Y : Type) := Y → Y → Prop

def Accept (E : Rel (J × X)) (y : J → X) :=
  ∀ j k, j ≠ k → E (j,y j) (k,y k)

def mask (E : Rel (J × X)) (y : J → X) : K :=
  if Accept E y then 1 else 0

variable {E : Rel (J × X)} {p : J → A → X → K}

def LinearLinks (E : Rel (J × X)) (p : J → A → X → K) :=
  ∀ j v, (fun z => if E (j,z) v then 1 else (0:K)) ∈ words (p j) 1

theorem mask_low (he : ∀ ⦃u v⦄, E u v → E v u) (hp : LinearLinks E p) (j : J) :
    mask E ∈ low (words (p j) (Fintype.card J)) j := by
  intro y
  by_cases h : ∀ i, i ≠ j → ∀ k, k ≠ j → i ≠ k → E (i,y i) (k,y k)
  · let F (i : J) (z : X) : K :=
      if i = j then 1 else if E (j,z) (i,y i) then 1 else 0
    have hf (i) : F i ∈ words (p j) 1 := by
      by_cases e : i = j
      · simpa [F,e] using (constant (r:=1) (p j) 1)
      simpa [F,e] using hp j (i,y i)
    have heq : (fun z => mask E (update y j z)) = ∏ i, F i := by
      funext z
      rw [mask,Finset.prod_apply]
      by_cases hz : Accept E (update y j z)
      · rw [ite_eq_left hz,eq_comm]
        refine prod_eq_one fun i _ => ?_
        by_cases e : i = j
        · simp [F,e]
        have hi := hz j i (Ne.symm e)
        rw [update_self,update_of_ne e] at hi
        simp [F,e,hi]
      have hn : ∃ i, i ≠ j ∧ ¬ E (j,z) (i,y i) := by
        by_contra! hh
        apply hz
        intro i k hik
        by_cases ei : i = j
        · subst i
          rw [update_self,update_of_ne (Ne.symm hik)]
          exact hh k (Ne.symm hik)
        by_cases ek : k = j
        · subst k
          rw [update_self,update_of_ne ei]
          exact he (hh _ ei)
        rw [update_of_ne ei,update_of_ne ek]
        exact h i ei k ek hik
      obtain ⟨i,hi,hz'⟩ := hn
      rw [ite_eq_right hz,eq_comm]
      exact prod_eq_zero (mem_univ i) (by simp [F,hi,hz'])
    rw [heq]
    simpa using product (b:=F) univ (fun _ => 1) (fun i _ => hf i)
  have hz : (fun z => mask E (update y j z)) = 0 := by
    funext z
    apply ite_eq_right
    intro h'
    apply h
    intro i hi k hk hik
    simpa [update_of_ne hi,update_of_ne hk] using h' i k hik
  rw [hz]
  exact Submodule.zero_mem _

end Ramsey.Slice
