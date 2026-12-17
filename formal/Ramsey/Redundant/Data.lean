module
public import Ramsey.Redundant.Sole

/-! # Partition of the data cube by zero, singleton or first two ones -/

@[expose] public section
noncomputable section
open scoped Classical
open Module Submodule Finset
namespace Ramsey.Redundant
open Critical
open Parity (K Func Space Point ProductProof V)

variable {n : ℕ}

abbrev Pair (n : ℕ) := {p : Fin n × Fin n // p.1 < p.2}
abbrev Idx (n : ℕ) := (Fin n ⊕ Fin n) ⊕ (Bool ⊕ Pair n)

theorem size (n : ℕ) : Fintype.card (Idx n) = 2*n+2+n.choose 2 := by
  unfold Idx Pair
  rw [Fintype.card_sum,Fintype.card_sum,Fintype.card_sum,Fintype.card_subtype,
    Fintype.card_product_filter_lt]
  simp
  omega

variable {v : Point (Fin n)} {i j : Fin n} {p q : Pair n}

def Nil (v : Point (Fin n)) := ∀ l, v l = false
def Single (v : Point (Fin n)) (i : Fin n) := ∀ l, v l = true ↔ l = i
def First (v : Point (Fin n)) (p : Pair n) :=
  v p.val.1 = true ∧ v p.val.2 = true ∧
  ∀ l, l < p.val.2 → l ≠ p.val.1 → v l = false

theorem Single.at_self (h : Single v i) : v i = true := (h i).mpr rfl
theorem Single.unique (h : Single v i) (h' : Single v j) : i = j := (h' i).mp h.at_self
theorem Single.nonempty (h : Single v i) : ¬ Nil v := fun hn => by
  simpa [hn i] using h.at_self

theorem First.nonempty (h : First v p) : ¬ Nil v := fun hn => by
  simpa [hn _] using h.1

theorem First.multiple (h : First v p) (i) : ¬ Single v i := by
  intro hs
  exact p.property.ne (((hs _).mp h.1).trans ((hs _).mp h.2.1).symm)

theorem First.min (h : First v p) {j} (hj : v j = true) : p.val.1 ≤ j := by
  by_contra! hn
  simp [h.2.2 _ (hn.trans p.property) hn.ne] at hj

theorem First.next (h : First v p) {j} (hj : v j = true) (hne : j ≠ p.val.1) :
    p.val.2 ≤ j := by
  by_contra! hn
  simp [h.2.2 _ hn hne] at hj

theorem First.unique (h : First v p) (h' : First v q) : p = q := by
  have e := le_antisymm (h.min h'.1) (h'.min h.1)
  refine Subtype.ext (Prod.ext e (le_antisymm (h.next h'.2.1 ?_) (h'.next h.2.1 ?_)))
  · rw [e]; exact q.property.ne'
  rw [← e]; exact p.property.ne'

theorem split_data (v : Point (Fin n)) : Nil v ∨ (∃ i, Single v i) ∨ ∃ p, First v p := by
  let S := univ.filter (fun i => v i = true)
  have mem (i) : i ∈ S ↔ v i = true := by simp [S]
  by_cases h : S.Nonempty
  · let i := S.min' h
    have hi : i ∈ S := min'_mem _ _
    have hi' := (mem i).mp hi
    let T := S.erase i
    by_cases ht : T.Nonempty
    · let j := T.min' ht
      have hj : j ∈ T := min'_mem _ _
      obtain ⟨hne,hj'⟩ := mem_erase.mp hj
      have lt : i < j := lt_of_le_of_ne (min'_le _ _ hj') hne.symm
      refine .inr (.inr ⟨⟨(i,j),lt⟩,hi',(mem _).mp hj',?_⟩)
      intro l hl hl'
      by_contra! hn
      exact (not_le.mpr hl) (min'_le T _ (mem_erase.mpr ⟨hl',(mem _).mpr (by simpa using hn)⟩))
    refine .inr (.inl ⟨i,fun l => ⟨fun hl => ?_,fun e => e.symm ▸ hi'⟩⟩)
    by_contra hn
    exact ht ⟨l,mem_erase.mpr ⟨hn,(mem _).mpr hl⟩⟩
  left
  intro l
  by_contra! hn
  exact h ⟨l,(mem _).mpr (by simpa using hn)⟩

def once (i : Fin n) : Point (Fin n) := fun l => decide (l=i)
def twice (p : Pair n) : Point (Fin n) := fun l => decide (l=p.val.1 ∨ l=p.val.2)

theorem single_once (i : Fin n) : Single (once i) i := by simp [Single,once]

theorem first_twice (p : Pair n) : First (twice p) p := by
  refine ⟨by simp [twice],by simp [twice],fun l hl hn => ?_⟩
  simp [twice,hn,hl.ne]

end Ramsey.Redundant
