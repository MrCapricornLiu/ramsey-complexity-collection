module
public import Ramsey.UniformMatrix.Rounding

/-! # A simultaneous certificate for all deletion masks -/

@[expose] public section
noncomputable section
open Finset
open scoped Classical BigOperators
namespace Ramsey.UniformMatrix

variable {E : Type} [Fintype E] {K : Set (E → ℝ)}

/-- The coefficient on an unavailable or diagonal entry can be zero. -/
def certificate (K : Set (E → ℝ)) (B G : E → Prop) : ℝ :=
  peak K (fun u => ∑ i, (flag (B i) - flag (G i)) * max (u i) 0)

theorem certificate_nonneg (hk : IsCompact K) (hz : 0 ∈ K) (B G : E → Prop) :
    0 ≤ certificate K B G := by
  let f := fun u : E → ℝ => ∑ i, (flag (B i) - flag (G i)) * max (u i) 0
  have hc : Continuous f := by unfold f; fun_prop
  have h := le_peak hk hc hz
  have he : f 0 = 0 := by simp [f]
  exact he.symm.le.trans h

private theorem saddle (hk : IsCompact K) (hne : K.Nonempty) (hc : Convex ℝ K)
    (r g : E → ℝ) (hg : 0 ≤ g) :
    ∃ m ∈ Set.Icc (0 : E → ℝ) g, ∃ v ∈ K,
      ∀ x ∈ Set.Icc (0 : E → ℝ) g, ∀ u ∈ K, (r-m) ⬝ᵥ u ≤ (r-x) ⬝ᵥ v := by
  let L := Set.Icc (0 : E → ℝ) g
  have cL : Convex ℝ L := convex_Icc _ _
  have hn : L.Nonempty := Set.nonempty_Icc.mpr hg
  have hp (u : E → ℝ) : Continuous fun x => (r-x) ⬝ᵥ u :=
    (continuous_const.sub continuous_id).dotProduct continuous_const
  have hq (x : E → ℝ) : Continuous fun u => (r-x) ⬝ᵥ u :=
    continuous_const.dotProduct continuous_id
  have cp (u : E → ℝ) : ConvexOn ℝ L (fun x => (r-x) ⬝ᵥ u) := by
    refine ⟨cL, ?_⟩
    intro x _ y _ a b _ _ h
    simp only [sub_dotProduct, add_dotProduct, smul_dotProduct, smul_eq_mul]
    linarith only [congrArg (fun z : ℝ => z * (r ⬝ᵥ u)) h]
  have cq (x : E → ℝ) : ConcaveOn ℝ K (fun u => (r-x) ⬝ᵥ u) := by
    refine ⟨hc, ?_⟩
    intro u _ v _ a b _ _ _
    simp only [dotProduct_add, dotProduct_smul, le_refl]
  exact Sion.exists_isSaddlePointOn (f := fun x u => (r-x) ⬝ᵥ u)
    hn cL isCompact_Icc (fun u _ => (hp u).continuousOn.lowerSemicontinuousOn)
    (fun u _ => (cp u).quasiconvexOn) hc hne hk
    (fun x _ => (hq x).continuousOn.upperSemicontinuousOn)
    (fun x _ => (cq x).quasiconcaveOn)

/-- One certificate works for every submask of the bad entries.
At the saddle point the fractional player can answer the opposing test
by taking all its positive coordinates that lie in the good mask. -/
theorem fractional (hk : IsCompact K) (hne : K.Nonempty) (hc : Convex ℝ K)
    (B G R : E → Prop) (hr : ∀ i, R i → B i) :
    ∃ m ∈ Set.Icc (0 : E → ℝ) (fun i => flag (G i)),
      ∀ u ∈ K, ((fun i => flag (R i)) - m) ⬝ᵥ u ≤ certificate K B G := by
  let r := fun i => flag (R i)
  let g := fun i => flag (G i)
  have hg : 0 ≤ g := by
    intro i
    change 0 ≤ flag (G i)
    unfold flag
    split <;> norm_num
  obtain ⟨m, hm, v, hv, hs⟩ := saddle hk hne hc r g hg
  let x := fun i => if 0 ≤ v i then g i else 0
  have hx : x ∈ Set.Icc (0 : E → ℝ) g := by
    constructor
    · intro i
      by_cases hi : 0 ≤ v i
      · simpa only [x, ite_eq_left hi] using hg i
      · simp [x, hi]
    · intro i
      by_cases hi : 0 ≤ v i
      · simp [x, hi]
      · simpa only [x, ite_eq_right hi, Pi.zero_apply] using hg i
  refine ⟨m, hm, fun u hu => (hs x hx u hu).trans ?_⟩
  let f := fun z : E → ℝ => ∑ i, (flag (B i) - flag (G i)) * max (z i) 0
  have hf : Continuous f := by unfold f; fun_prop
  refine le_trans ?_ (le_peak hk hf hv)
  unfold dotProduct f
  refine sum_le_sum fun i _ => ?_
  rw [Pi.sub_apply]
  by_cases hi : 0 ≤ v i
  · rw [max_eq_left hi]
    apply mul_le_mul_of_nonneg_right _ hi
    simp only [x, ite_eq_left hi, r, g, sub_le_sub_iff_right]
    by_cases h : R i
    · simp [flag, h, hr i h]
    · simp [flag, h]
      split <;> norm_num
  · rw [max_eq_right (le_of_not_ge hi), mul_zero]
    apply mul_nonpos_of_nonneg_of_nonpos _ (le_of_not_ge hi)
    simp only [x, ite_eq_right hi, sub_zero, r, flag]
    split <;> norm_num

/-- Integral cost is at most the certificate plus one expected random-sign cost. -/
theorem integral (hk : IsCompact K) (hne : K.Nonempty) (hc : Convex ℝ K)
    (B G R : E → Prop) (hr : ∀ i, R i → B i) :
    ∃ M : E → Prop, (∀ i, M i → G i) ∧ ∀ u ∈ K,
      (fun i => flag (R i) - flag (M i)) ⬝ᵥ u ≤ certificate K B G + complexity K := by
  obtain ⟨m, hm, hu⟩ := fractional hk hne hc B G R hr
  have hhi (i : E) : m i ≤ 1 := by
    apply (hm.2 i).trans
    change flag (G i) ≤ 1
    unfold flag
    split <;> norm_num
  obtain ⟨M, hM, he⟩ := round_integral hk hne m hm.1 hhi
  refine ⟨M, ?_, fun u h => ?_⟩
  · intro i hi
    by_contra hG
    have hpos : 0 < flag (G i) := (hM i hi).trans_le (hm.2 i)
    simp [flag, hG] at hpos
  · have eq : (fun i => flag (R i) - flag (M i)) =
        ((fun i => flag (R i)) - m) + (fun i => m i - flag (M i)) := by
      funext i
      simp
    rw [eq, add_dotProduct]
    exact add_le_add (hu u h) ((le_support hk h _).trans he)

end Ramsey.UniformMatrix
