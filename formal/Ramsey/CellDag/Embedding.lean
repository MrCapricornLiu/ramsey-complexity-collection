module
public import Ramsey.CellDag.Pin
public import Ramsey.Window.Universal

/-! # Embedding a row in a disjoint bipartite restriction -/

@[expose] public section
noncomputable section
open scoped Classical BigOperators
open Function Finset Filter
namespace Ramsey.CellDag

open Local (Pair left right)
open Parity

variable {m n : ℕ}

def bump (n : ℕ) : Pair n ↪ Pair (n+1) :=
  (Fin.succEmb n).sumMap (Fin.succEmb n)

def fixed (i : Pair (n+1)) : Bool :=
  Sum.elim (fun _ => false) (fun _ => true) i

def subpoint (e : Fin m ↪ Pair n) (x : Vert m) : Local.Point (n+1) :=
  extend (e.trans (bump n)) x fixed

def pairAt (e : Fin m ↪ Pair n) (x : Vert m) : Vert (n+1) × Vert (n+1) :=
  (left (subpoint e x), right (subpoint e x))

theorem pinned_left (e : Fin m ↪ Pair n) (x : Vert m) : (pairAt e x).1 0 = false := by
  change extend (e.trans (bump n)) x fixed (.inl 0) = _
  rw [extend_apply' _ _ _ ?_]
  · rfl
  rintro ⟨i,h⟩
  change bump n (e i) = _ at h
  cases h' : e i <;> simp [bump,h'] at h

theorem pinned_right (e : Fin m ↪ Pair n) (x : Vert m) : (pairAt e x).2 0 = true := by
  change extend (e.trans (bump n)) x fixed (.inr 0) = _
  rw [extend_apply' _ _ _ ?_]
  · rfl
  rintro ⟨i,h⟩
  change bump n (e i) = _ at h
  cases h' : e i <;> simp [bump,h'] at h

theorem pair_ne (e : Fin m ↪ Pair n) (x y : Vert m) :
    (pairAt e x).1 ≠ (pairAt e y).2 := by
  intro h
  simpa only [pinned_left,pinned_right,Bool.false_eq_true] using congrFun h 0

theorem subpoint_inj (e : Fin m ↪ Pair n) : Injective (subpoint e) := by
  intro x y h
  funext i
  have he := congrFun h (e.trans (bump n) i)
  simpa only [subpoint,(e.trans (bump n)).injective.extend_apply] using he

theorem pairAt_inj (e : Fin m ↪ Pair n) : Injective (pairAt e) :=
  (Equiv.sumArrowEquivProdArrow _ _ _).injective.comp (subpoint_inj e)

theorem subpoint_linear (e : Fin m ↪ Pair n) (i : Pair (n+1)) :
    coord i ∘ subpoint e ∈ V (Fin m) 1 := by
  by_cases h : ∃ j, e.trans (bump n) j = i
  · obtain ⟨j,rfl⟩ := h
    have he : coord (e.trans (bump n) j) ∘ subpoint e = coord j := by
      funext x
      simp only [comp_apply,coord,subpoint,(e.trans (bump n)).injective.extend_apply]
    exact he.symm ▸ coord_V _
  have he : coord i ∘ subpoint e = (if fixed i then (1:K) else 0) • (1 : Func (Fin m)) := by
    funext x
    simp only [comp_apply,coord,subpoint,extend_apply' _ _ _ h,Pi.smul_apply,Pi.one_apply,smul_eq_mul,mul_one]
  rw [he]
  exact Submodule.smul_mem _ _ (one_V _ _)

end Ramsey.CellDag
