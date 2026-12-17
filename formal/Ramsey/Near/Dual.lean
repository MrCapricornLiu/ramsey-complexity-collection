module
public import Ramsey.Local.Dual

/-! # Low-degree witnesses from dual checks

The coefficient on a large set of variables is the scalar product
with a low-degree word on its complement.
-/

@[expose] public section
noncomputable section
open scoped Classical
open Finset
namespace Ramsey.Near
open Parity (K Func V)
open Local (point_expansion negMon negMon_mem)

variable {σ : Type} [Fintype σ] {r d : ℕ}

theorem dual {f : Func σ} (h : ∀ g ∈ V σ r, ∑ w, f w * g w = 0)
    (hd : Fintype.card σ ≤ r+d+1) : f ∈ V σ d := by
  have he : f = ∑ s ∈ (univ : Finset σ).powerset,
      (∑ w, f w * negMon (univ \ s) w) • bitMon K s := by
    calc
      _ = ∑ w, f w • Pi.single w (1 : K) := by
        funext x
        simp [Finset.sum_apply,Pi.single_apply]
      _ = _ := by
        simp_rw [point_expansion,Finset.smul_sum,smul_smul]
        rw [sum_comm]
        simp_rw [Finset.sum_smul]
  rw [he]
  refine Submodule.sum_mem _ fun s hs => ?_
  by_cases hsd : s.card ≤ d
  · exact Submodule.smul_mem _ _ (Parity.bitMon_V hsd)
  have hc : (univ \ s).card ≤ r := by
    rw [card_sdiff_of_subset (mem_powerset.mp hs),card_univ]
    omega
  rw [h _ (Parity.V_mono σ hc (negMon_mem _)),zero_smul]
  exact Submodule.zero_mem _

end Ramsey.Near
