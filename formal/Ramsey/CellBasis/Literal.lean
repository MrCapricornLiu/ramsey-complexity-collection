module
public import Ramsey.CellBasis.Ball

/-! # A triangular system of tests on a Hamming ball -/

@[expose] public section
noncomputable section
open Function Finset Filter Module
open scoped Classical BigOperators

namespace Ramsey.CellBasis
open Parity CellTree

variable {n d : ℕ}

def mismatch (a : Cube n) (i : Fin n) : Func (Fin n) :=
  fun x => if a i ≠ x i then 1 else 0

theorem mismatch_low (a : Cube n) (i : Fin n) : mismatch a i ∈ V (Fin n) 1 := by
  cases ha : a i with
  | false =>
    have he : mismatch a i = coord i := by
      funext x
      cases hx : x i <;> simp [mismatch,coord,ha,hx]
    rw [he]
    exact coord_V i
  | true =>
    have he : mismatch a i = 1 - coord i := by
      funext x
      cases hx : x i <;> simp [mismatch,coord,ha,hx]
    rw [he]
    exact Submodule.sub_mem _ (one_V _ _) (coord_V i)

theorem mismatch_prod (a : Cube n) (S : Finset (Fin n)) :
    (∏ i ∈ S, mismatch a i) ∈ V (Fin n) S.card := by
  induction S using Finset.induction_on with
  | empty =>
    rw [prod_empty]
    exact one_V _ _
  | @insert i S hi ih =>
    rw [prod_insert hi,card_insert_of_notMem hi,mul_comm]
    exact mul_V ih (mismatch_low a i)

/-- The test for x accepts exactly the points whose set of changed
coordinates contains that of x, relative to the same centre a. -/
def test (a x : Cube n) : Func (Fin n) := ∏ i ∈ changes a x, mismatch a i

theorem test_low {a x : Cube n} (hx : hammingDist a x ≤ d) : test a x ∈ V (Fin n) d :=
  V_mono _ hx (mismatch_prod a (changes a x))

theorem test_self (a x : Cube n) : test a x x = 1 := by
  rw [test,Finset.prod_apply]
  exact prod_eq_one fun i hi => ite_eq_left (mem_changes.mp hi)

theorem test_zero {a x y : Cube n} (hy : hammingDist a y ≤ hammingDist a x) (hne : y ≠ x) :
    test a x y = 0 := by
  have hn : ¬ changes a x ⊆ changes a y := fun h =>
    hne ((changes_inj a) (eq_of_subset_of_card_le h hy)).symm
  obtain ⟨i,hi,hh⟩ := Finset.not_subset.mp hn
  rw [test,Finset.prod_apply]
  exact prod_eq_zero hi (ite_eq_right (fun e => hh (mem_changes.mpr e)))

end Ramsey.CellBasis
