module
public import Ramsey.CoreCost.Goal

/-! # Inserting the last position in a partial ordering -/

@[expose] public section
noncomputable section
open scoped Classical BigOperators
open Function Finset Filter
namespace Ramsey.CoreCost

variable {I : Type} {S T : Finset I} {π : I → ℕ} {j : I} {W : I → I → ℝ}

def put (T : Finset I) (π : I → ℕ) (j : I) : I → ℕ :=
  fun i => if i = j then T.card + 1 else π i

theorem put_order (hj : j ∉ T) (hπ : OrderOn T π) :
    OrderOn (insert j T) (put T π j) := by
  constructor
  · intro x hx y hy h
    simp only [mem_coe,mem_insert] at hx hy
    by_cases hxj : x = j
    · subst x
      by_contra h'
      simp [put,Ne.symm h'] at h
      exact (hπ.2 y).ne h.symm
    by_cases hyj : y = j
    · subst y
      simp [put,hxj] at h
      exact ((hπ.2 x).ne h).elim
    simp [put,hxj,hyj] at h
    exact hπ.1 (hx.resolve_left hxj) (hy.resolve_left hyj) h
  · intro x
    rw [card_insert_of_notMem hj,put]
    split
    · exact Nat.lt_add_one _
    exact Nat.lt_succ_of_lt (hπ.2 _)

theorem put_self (S : Finset I) (hπ : OrderOn T π) (hj : j ∉ T) :
    preceding S (insert j T) (put T π j) j = S ∪ T := by
  unfold preceding
  congr 1
  ext x
  by_cases hx : x = j
  · subst x; simp [hj]
  simp [put,hx,Nat.lt_succ_iff.mp (hπ.2 x)]

theorem put_other (S : Finset I) (hπ : OrderOn T π) (hj : j ∉ T) {i : I} (hi : i ∈ T) :
    preceding S (insert j T) (put T π j) i = preceding S T π i := by
  have hij : i ≠ j := by rintro rfl; contradiction
  unfold preceding
  congr 1
  ext x
  by_cases hx : x = j
  · subst x; simp [put,hj,hij,not_lt.mpr (hπ.2 i).le]
  simp [put,hx,hij]

theorem put_cost (S : Finset I) (hπ : OrderOn T π) (hj : j ∉ T) (m : ℝ)
    (h : load W (S ∪ T) j ≤ m) :
    excess W m S (insert j T) (put T π j) = excess W m S T π := by
  rw [excess,sum_insert hj,put_self S hπ hj,max_eq_right (sub_nonpos.mpr h),zero_add]
  exact sum_congr rfl (fun i hi => by rw [put_other S hπ hj hi])

theorem some_order (T : Finset I) : ∃ π, OrderOn T π := by
  induction T using Finset.induction_on with
  | empty => exact ⟨fun _ => 0, by simp [OrderOn]⟩
  | @insert j S hj ih =>
    obtain ⟨π,hπ⟩ := ih
    exact ⟨_,put_order hj hπ⟩

end Ramsey.CoreCost
