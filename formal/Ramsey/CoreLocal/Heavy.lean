module
public import Ramsey.CoreLocal.Windows

/-! # The average probability of labels with excessive initial load -/

@[expose] public section
noncomputable section
open Finset
open scoped Classical BigOperators
namespace Ramsey.CoreLocal

open CoreCost CoreFlow UniformMatrix

variable {I V : Type} [Fintype I] [Fintype V]
  {W B U : Table I V} {H P : I → I → ℝ} {p : I → V → ℝ} {π : I → ℕ}
  {k η D z χ Δ ξ ν : ℝ} {s r : ℕ}

def heavy (W B : Table I V) (p : I → V → ℝ) (π : I → ℕ) (M : ℝ) (j : I) : Finset V :=
  univ.filter fun v => M < initial W B p π j v

private theorem prefix_lower (hw : Integral W B) (hp : ProductLaw p) (hk : Kernel P)
    (hπ : OrderOn univ π) (hz : ∀ j, load P (before π univ j) j ≤ z) (hΔ : 4*(s:ℝ) ≤ Δ)
    {j : I} (hj : j ∈ band π r s) {v : V} (hv : v ∈ heavy W B p π (z+Δ) j) :
    Δ/2 ≤ early W B p (prefixSet π r) j v - load P (prefixSet π r) j := by
  have hpre := prefix_before hj
  have h₁ : load P (prefixSet π r) j ≤ z :=
    (sum_le_sum_of_subset_of_nonneg hpre (fun i _ _ => hk.lo j i)).trans (hz j)
  have h₂ := (early_range hw hp (before π univ j \ prefixSet π r) j v).2
  have h₃ : ((before π univ j \ prefixSet π r).card:ℝ) ≤ s :=
    Nat.cast_le.mpr (prefix_missing hπ hj)
  have h₄ := (mem_filter.mp hv).2
  unfold initial at h₄
  unfold early at h₂ ⊢
  rw [sum_sdiff_eq_sub hpre] at h₂
  linarith only [h₁,h₂,h₃,h₄,hΔ]

variable [Nonempty I]

theorem heavy_total (hw : Integral W B) (hm : Marking W B H U) (hk : Kernel P)
    (hp : ∀ i, Dist (p i) k) (hc : CutAll W k η D) (he : 0 ≤ η+D*k)
    (hU : mixedC4 p U ≤ ξ^4) (hP : ∀ S, |mass H S - mass P S| ≤ ν*(Fintype.card I : ℝ)^2)
    (hπ : OrderOn univ π) (hz : ∀ j, load P (before π univ j) j ≤ z)
    (hr : Room (Fintype.card I) s χ Δ ξ ν (η+D*k)) :
    (∑ j, ∑ v ∈ heavy W B p π (z+Δ) j, p j v) ≤ χ^2*Fintype.card I := by
  let R := heavy W B p π (z+Δ)
  let b (j : I) := ∑ v ∈ R j, p j v
  have hq := productLaw_of_dist hp
  obtain ⟨hs,hΔ,_,_,hξ,_,hroom⟩ := hr
  have hd : 0 < Δ := lt_of_lt_of_le (by positivity) hΔ
  have hb (j : I) : 0 ≤ b j := sum_nonneg fun v _ => hq.nonneg j v
  have hempty (j : I) (hj : π j < s) : b j = 0 := by
    unfold b
    refine sum_eq_zero fun v hv => False.elim ?_
    have hj' : j ∈ band π 0 s := by simp [band, hj]
    have h := prefix_lower hw hq hk hπ hz hΔ hj' hv
    simp [prefixSet, early, load] at h
    linarith only [hd,h]
  have hbound (r : ℕ) : Δ/2 * (∑ j ∈ band π r s, b j) ≤
      (ξ + (η+D*k) + 3*ν)*(Fintype.card I:ℝ)^2 := by
    refine le_trans ?_ (early_cut hw hm hk hp hc he hξ hU hP (prefix_disjoint π r s) R)
    rw [mul_sum]
    refine sum_le_sum fun j hj => ?_
    unfold b
    rw [mul_sum]
    refine sum_le_sum fun v hv => ?_
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_left (prefix_lower hw hq hk hπ hz hΔ hj hv) (hq.nonneg j v)
  have hsum := sum_le_sum (s := range (Fintype.card I + 1)) fun r _ => hbound r
  rw [← mul_sum, sum_const, nsmul_eq_mul, card_range, Nat.cast_add, Nat.cast_one] at hsum
  have hl := (mul_le_mul_of_nonneg_left (windows_cover hπ b hb hempty)
    (show 0 ≤ Δ/2 by positivity)).trans hsum
  change (∑ j, b j) ≤ _
  apply le_of_mul_le_mul_left _ (show 0 < (s:ℝ)*Δ by positivity)
  linarith only [hl, mul_le_mul_of_nonneg_right hroom (Nat.cast_nonneg (α := ℝ) (Fintype.card I))]

end Ramsey.CoreLocal
