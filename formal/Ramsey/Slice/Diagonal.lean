module
public import Ramsey.Slice.Challenge
public import Ramsey.Coordinate

/-! # A diagonal test against a common slice space

If arrays supported on each point of the diagonal are all sums of
one-coordinate slices from a fixed code, that code is the full space.
The same conclusion holds with arbitrary coefficients on the other
coordinates.
-/

@[expose] public section
noncomputable section
open scoped Classical
open Function Finset Submodule Module
namespace Ramsey.Slice
open Parity (K)

variable {X J : Type} [Fintype X] [DecidableEq J]
    {U : Submodule K (X → K)} {T : Finset J}

def diag (x : X) (T : Finset J) (y : J → X) : K :=
  ∏ j ∈ T, (Pi.single x 1 : X → K) (y j)

theorem diag_mem (x : X) (h : diag x T ∈ lows U T) : Pi.single x (1 : K) ∈ U := by
  rw [← Subspace.forall_mem_dualAnnihilator_apply_eq_zero_iff]
  intro φ hφ
  by_contra hn
  have he : φ (Pi.single x 1) = 1 := (show ∀ b : K, b ≠ 0 → b = 1 by decide) _ hn
  let P : (X → K) →ₗ[K] (X → K) :=
    { toFun := fun u _ => φ u
      map_add' := fun u v => by ext; simp
      map_smul' := fun a v => by ext; simp }
  induction T using Finset.induction_on with
  | empty =>
    have hz : diag x (∅ : Finset J) = 0 := by simpa [lows] using h
    simpa [diag] using congrFun hz (fun _ => x)
  | @insert j T hj ih =>
    rw [lows_insert] at h
    obtain ⟨f,hf,g,hg,e⟩ := Submodule.mem_sup.mp h
    have h0 : along j P f = 0 := by
      funext y
      exact (Submodule.mem_dualAnnihilator φ).mp hφ _ (hf y)
    have ht : along j P (diag x (insert j T)) = diag x T := by
      funext y
      have hy : (fun v => diag x (insert j T) (update y j v)) =
          diag x T y • Pi.single x (1 : K) := by
        funext v
        rw [diag,prod_insert hj,update_self,Pi.smul_apply,smul_eq_mul,mul_comm]
        exact congrArg (· * (Pi.single x 1 : X → K) v) (prod_congr rfl fun i hi => by
          rw [update_of_ne (show i ≠ j by rintro rfl; contradiction)])
      rw [along_apply,hy]
      change φ (diag x T y • Pi.single x 1) = _
      rw [map_smul,smul_eq_mul,he,mul_one]
    apply ih
    rw [← ht,← e,map_add,h0,zero_add]
    exact along_lows P hj hg

theorem diag_rank (h : ∀ x, diag x T ∈ lows U T) :
    Fintype.card X ≤ finrank K U := by
  have htop : U = ⊤ := by
    apply top_unique
    intro f _
    rw [← Finset.univ_sum_single f]
    apply Submodule.sum_mem
    intro x _
    have he := U.smul_mem (f x) (diag_mem x (h x))
    rwa [← Pi.single_smul,smul_eq_mul,mul_one] at he
  rw [htop,finrank_top,finrank_pi]

end Ramsey.Slice
