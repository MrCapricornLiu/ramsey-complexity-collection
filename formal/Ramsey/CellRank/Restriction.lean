module
public import Ramsey.CellRank.Basic

/-! # Restriction to a punctured cube and its degree filtration -/

@[expose] public section
noncomputable section
open Function Finset Filter Module
open scoped Classical BigOperators

namespace Ramsey.CellRank
open Parity CellTree CellBasis CellDag

variable {n : ℕ}

def restrictTo (T : Finset (Vert n)) : Func (Fin n) →ₗ[K] (T → K) where
  toFun f x := f x.val
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def mon (T : Finset (Vert n)) (S : Finset (Fin n)) := restrictTo T (bitMon K S)

theorem mon_mul (T : Finset (Vert n)) (S U : Finset (Fin n)) :
    mon T S * mon T U = mon T (S ∪ U) := by
  unfold mon
  rw [← bitMon_mul]
  rfl

def filtration (d : ℕ) (T : Finset (Vert n)) : Submodule K (T → K) :=
  Submodule.span K (mon T '' {S | S.card ≤ d})

theorem restriction_range (d : ℕ) (T : Finset (Vert n)) :
    LinearMap.range ((restrictTo T).domRestrict (V (Fin n) d)) = filtration d T := by
  rw [LinearMap.range_domRestrict,V,rm,Submodule.map_span,filtration]
  congr 1
  ext f
  simp [mon]

theorem restriction_ker (d : ℕ) (T : Finset (Vert n)) :
    LinearMap.ker ((restrictTo T).domRestrict (V (Fin n) d)) =
      (Submodule.span K (evalAt d '' (T : Set (Vert n)))).dualCoannihilator := by
  apply SetLike.coe_injective
  rw [Submodule.coe_dualCoannihilator_span]
  ext p
  rw [SetLike.mem_coe,LinearMap.mem_ker]
  constructor
  · rintro h _ ⟨x,hx,rfl⟩
    exact congrFun h ⟨x,hx⟩
  · intro h
    funext x
    exact h _ ⟨x.val,x.property,rfl⟩

/-- The two definitions of rank use the row and column spaces
of the same evaluation matrix. -/
theorem rk_filtration (d : ℕ) (T : Finset (Vert n)) :
    rk d T = finrank K (filtration d T) := by
  have h := ((restrictTo T).domRestrict (V (Fin n) d)).finrank_range_add_finrank_ker
  rw [restriction_range,restriction_ker] at h
  exact Nat.add_right_cancel
    ((Subspace.finrank_add_finrank_dualCoannihilator_eq _).trans h.symm)

theorem rk_all (T : Finset (Vert n)) : rk n T = T.card := by
  rw [full_iff_independent]
  let a : Vert n := fun _ => false
  apply independent_of_tests _ (fun x : T => hammingDist a x.val)
  intro x
  have hn : hammingDist a x.val ≤ n := by
    change (changes a x.val).card ≤ n
    simpa using card_le_univ (changes a x.val)
  exact ⟨⟨test a x.val,test_low hn⟩,test_self _ _,
    fun _ h hn => test_zero h (fun e => hn (Subtype.ext e))⟩

end Ramsey.CellRank
