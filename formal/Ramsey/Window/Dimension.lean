module
public import Ramsey.Window.Pairs

/-! # One sample per transposition orbit of the low-weight information set -/

@[expose] public section
noncomputable section
open scoped Classical BigOperators
open Finset Function Module Submodule
namespace Ramsey.Window
open Local (Pair Point Bad NoLocal Pieces)
open Parity (K Func V)


open Local (left right)

variable {m r : ℕ}

def ball (m r : ℕ) : Finset (Finset (Pair m)) :=
  (univ : Finset (Pair m)).powerset.filter fun s => s.card ≤ r

def size (n r : ℕ) := ∑ i ∈ range (r+1), n.choose i

theorem ball_size (m r : ℕ) : (ball m r).card = size (2*m) r := by
  have := sum_card_fiberwise_eq_card_filter (univ : Finset (Pair m)).powerset
    (range (r+1)) Finset.card
  simp only [mem_range,Nat.lt_succ_iff,← powersetCard_eq_filter,card_powersetCard,
    card_univ,card_pair] at this
  exact this.symm

def word (s : Finset (Pair m)) : Point m := fun i => decide (i ∈ s)

theorem word_inj : Injective (word (m:=m)) := by
  intro s t h
  ext i
  simpa [word] using congrFun h i

def tr (s : Finset (Pair m)) : Finset (Pair m) :=
  s.map (Equiv.sumComm (Fin m) (Fin m)).toEmbedding

@[simp] theorem word_tr (s : Finset (Pair m)) : word (tr s) = rev (word s) := by
  funext i
  simp only [tr,word,rev,mem_map_equiv,comp_apply]
  rfl

theorem tr_inj : Injective (tr (m:=m)) := by
  intro s t he
  apply word_inj
  simpa using congrArg (fun u => rev (word u)) he

theorem tr_mem {s : Finset (Pair m)} (hs : s ∈ ball m r) : tr s ∈ ball m r := by
  simpa [ball,tr] using hs

def first (s : Finset (Pair m)) : Prop :=
  name (left (word s)) ≤ name (right (word s))

def half (m r : ℕ) := (ball m r).filter first

theorem dim_le : finrank K (S m r) ≤ (half m r).card := by
  let ev : symmetric m r →ₗ[K] (↥(half m r) → K) :=
    ⟨⟨fun f s => f.val (word s.val),fun _ _ => rfl⟩,fun _ _ => rfl⟩
  have hinj : Injective ev := by
    rw [← LinearMap.ker_eq_bot,LinearMap.ker_eq_bot']
    intro f hf
    have hv (s : Finset (Pair m)) (hs : s ∈ ball m r) (hh : first s) :
        f.val (word s) = 0 := congrFun hf ⟨s,mem_filter.mpr ⟨hs,hh⟩⟩
    apply Subtype.ext
    refine Local.origin_info f.property.1 ?_
    intro s hs
    have ha : s ∈ ball m r := by simp [ball,hs]
    change f.val (word s) = 0
    by_cases hh : first s
    · exact hv s ha hh
    have ht : first (tr s) := by
      rw [first,word_tr]
      exact le_of_not_ge hh
    simpa only [word_tr,f.property.2] using hv (tr s) (tr_mem ha) ht
  apply (Submodule.finrank_map_le _ _).trans
  simpa only [finrank_pi,Fintype.card_coe] using LinearMap.finrank_le_finrank_of_injective hinj

theorem rank_bound (m r : ℕ) : 2*finrank K (S m r) ≤ size (2*m) r + 2^m := by
  let diag := fun s : Finset (Pair m) => left (word s) = right (word s)
  have hd : ((half m r).filter diag).card ≤ 2^m := by
    rw [← card_vert,← card_univ]
    refine card_le_card_of_injOn (fun s => left (word s)) (fun _ _ => mem_univ _) ?_
    intro s hs t ht he
    apply word_inj
    rw [← pt_lr (word s),← pt_lr (word t)]
    have h₁ : left (word s) = right (word s) := (mem_filter.mp hs).2
    have h₂ : left (word t) = right (word t) := (mem_filter.mp ht).2
    change left (word s) = left (word t) at he
    rw [← h₁,← h₂,he]
  have hu : ((half m r).filter fun s => ¬diag s).card ≤
      ((ball m r).filter fun s => ¬first s).card := by
    refine card_le_card_of_injOn tr ?_ tr_inj.injOn
    intro s hs
    obtain ⟨h₁,h₂⟩ := mem_filter.mp hs
    obtain ⟨h₃,h₄⟩ := mem_filter.mp h₁
    refine mem_filter.mpr ⟨tr_mem h₃,?_⟩
    rw [first,word_tr]
    intro h
    exact h₂ ((Fintype.equivFin _).injective (le_antisymm h₄ h))
  have ha := card_filter_add_card_filter_not (s:=half m r) diag
  have hb := card_filter_add_card_filter_not (s:=ball m r) first
  change (half m r).card + _ = _ at hb
  rw [← ball_size]
  have := dim_le (m:=m) (r:=r)
  omega

end Ramsey.Window
