module
public import Ramsey.CoreCost.Peel

/-! # An ordering and its reverse together cover the last tranche -/

@[expose] public section
noncomputable section
open scoped Classical BigOperators
open Function Finset Filter
namespace Ramsey.CoreCost

variable {I : Type} {S T : Finset I} {π : I → ℕ} {i : I} {W : I → I → ℝ}

def backwards (T : Finset I) (π : I → ℕ) : I → ℕ := fun i => T.card - π i

theorem reversed (hπ : OrderOn T π) : OrderOn T (backwards T π) := by
  constructor
  · intro x hx y hy h
    exact hπ.1 hx hy (by
      have := hπ.2 x
      have := hπ.2 y
      unfold backwards at h
      omega)
  intro x
  unfold backwards
  omega

theorem opposite (hπ : OrderOn T π) (hW : Kernel W) (hs : Disjoint S T) (hi : i ∈ T) :
    load W (preceding S T π i) i + load W (preceding S T (backwards T π) i) i =
      load W S i + load W (S ∪ T) i := by
  have hl := hπ.2 i
  rw [load,load,load,load,preceding,preceding,sum_union (hs.mono_right (filter_subset _ _)),
      sum_union (hs.mono_right (filter_subset _ _)),sum_union hs]
  rw [add_add_add_comm,add_assoc,sum_filter,sum_filter,← sum_add_distrib]
  congr 2
  apply sum_congr rfl
  intro j hj
  rcases lt_trichotomy (π j) (π i) with h|h|h
  · have hh : ¬backwards T π j < backwards T π i := by unfold backwards; omega
    rw [ite_eq_left h,ite_eq_right hh,add_zero]
  · have hij := hπ.1 hj hi h
    subst j
    simp [hW.diag]
  have hj' := hπ.2 j
  have hh : backwards T π j < backwards T π i := by unfold backwards; omega
  rw [ite_eq_right h.not_gt,ite_eq_left hh,zero_add]

theorem base_charge (m a b : ℝ) (hm : 0 ≤ m) (ha : 0 ≤ a) (hb : 0 ≤ b) (h : m ≤ a+b) :
    max (a-m) 0 + max (b-m) 0 ≤ a+b-m := by
  rw [max_def,max_def]
  split_ifs <;> linarith

end Ramsey.CoreCost
