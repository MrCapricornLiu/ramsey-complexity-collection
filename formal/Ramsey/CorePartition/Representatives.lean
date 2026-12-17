module
public import Ramsey.CorePartition.Residual

/-! # One score for the cost, the residual and all small fibres -/

@[expose] public section
noncomputable section
open scoped Classical BigOperators
open Finset
namespace Ramsey.CorePartition

open CoreCost CoreLocal

variable {I V C : Type} [Fintype I] [Fintype V] {p : I → V → ℝ}

theorem joint_pick (hp : ProductLaw p) {K A δ : ℝ} (hK : 0 < K) (hA : A ≤ K/2)
    (hd : 0 < δ) (hd' : δ ≤ 1/4) {f g h : (I → V) → ℝ}
    (hf : ∀ z, 0 ≤ f z) (hg : ∀ z, 0 ≤ g z) (hh : ∀ z, 0 ≤ h z)
    (he : independent p f ≤ A) (he' : independent p g + independent p h ≤ δ^2) :
    ∃ z, f z ≤ A + δ*K ∧ g z ≤ δ ∧ h z < 1 := by
  let score (z : I → V) := δ * (f z / K) + (g z + h z)
  have hs : independent p score ≤ δ * (A/K) + δ^2 := by
    unfold score
    rw [independent_add,independent_mul,independent_div,independent_add]
    exact add_le_add (mul_le_mul_of_nonneg_left
      (div_le_div_of_nonneg_right he hK.le) hd.le) he'
  obtain ⟨z,hz⟩ := pick hp hs
  have h₀ : A/K ≤ 1/2 := (div_le_iff₀ hK).mpr (by linarith)
  have h₁ : δ * (A/K) + δ^2 ≤ δ := by
    linarith only [mul_le_mul_of_nonneg_left h₀ hd.le,
      mul_le_mul_of_nonneg_left hd' hd.le, hd]
  have hs' := hz.trans h₁
  unfold score at hz hs'
  have h₂ : 0 ≤ δ * (f z / K) := mul_nonneg hd.le (div_nonneg (hf z) hK.le)
  refine ⟨z,?_, by linarith only [hs',h₂,hh z],by linarith only [hs',h₂,hg z,hd']⟩
  have h₃ : f z / K ≤ A / K + δ :=
    le_of_mul_le_mul_left (by linarith only [hz,hg z,hh z]) hd
  have h₄ := (div_le_iff₀ hK).mp h₃
  rwa [add_mul,div_mul_cancel₀ A hK.ne'] at h₄

theorem flag_nn (P : Prop) : 0 ≤ flag P := by
  unfold flag
  split_ifs <;> norm_num

theorem tiny_ok {c : I × V → C} {r : I → V} {s : ℝ}
    (ht : tiny p c s r < 1) (i : I) : s ≤ volume p c i (c (i,r i)) := by
  have hi : flag (volume p c i (c (i,r i)) < s) ≤ tiny p c s r :=
    single_le_sum (fun j _ => flag_nn (volume p c j (c (j,r j)) < s)) (mem_univ i)
  by_contra! h
  simpa [flag,h] using hi.trans_lt ht

theorem representatives : RepresentativesGoal := by
  intro I V C _ _ _ _ p A c η δ s hp ha hr hd hd' hs h
  let J := CorePartition.density (mixedWeight p) (mixedKernel A) c
  have hJ : Block J := block_model hp ha c
  have ht (r : I → V) : 0 ≤ tiny p c s r := sum_nonneg fun _ _ => flag_nn _
  have hc (r : I → V) : 0 ≤ mixedC4 (selected p c r) (residual A c J) :=
    mixedC4_nonneg (selected_law hp c r) (residual_symm ha hJ c)
  have he := (add_le_add (selected_four hp ha hr) (tiny_mean hp c hs)).trans h
  obtain ⟨r,hm,hc',ht'⟩ := joint_pick hp (by positivity) (input_bound hp ha) hd hd'
    (typed_nonneg hJ c) hc ht (input_model hp ha c) he
  exact ⟨r,tiny_ok ht',hm,hc'⟩

end Ramsey.CorePartition
