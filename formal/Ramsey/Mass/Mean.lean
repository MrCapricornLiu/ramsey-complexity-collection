module
public import Ramsey.Mass.Defs

@[expose] public section

/-! # Averaging one choice, relative to the uniform distribution -/

noncomputable section
open scoped Classical BigOperators
open Finset
namespace Ramsey.Mass

variable {V I : Type} [Fintype V]

/-- A normalized density proportional to the weights of a position. -/
structure Draw (v : V → ℝ) where
  p : V → ℝ
  lo : ∀ x, 0 ≤ p x
  mass : (𝔼 x, p x) = 1
  hi : ∀ x, p x ≤ 2*v x

variable {v : V → ℝ}

theorem draw_exists (hv : ∀ x, 0 ≤ v x) (hz : 1/2 ≤ 𝔼 x, v x) : Nonempty (Draw v) := by
  let z := 𝔼 x, v x
  have hz' : 0 < z := lt_of_lt_of_le (by norm_num) hz
  refine ⟨fun x => v x * z⁻¹, fun x => mul_nonneg (hv x) (inv_nonneg.mpr hz'.le),?_,?_⟩
  · rw [← expect_mul]
    exact mul_inv_cancel₀ hz'.ne'
  intro x
  rw [mul_comm]
  exact mul_le_mul_of_nonneg_right ((inv_le_iff_one_le_mul₀ hz').mpr (by linarith)) (hv x)

def av (a : Draw v) (f : V → ℝ) := 𝔼 x, a.p x * f x

variable (a : Draw v)

theorem av_const (c : ℝ) : av a (fun _ => c) = c := by
  rw [av,← expect_mul,a.mass,one_mul]

theorem av_mono {f g : V → ℝ} (h : ∀ x, f x ≤ g x) : av a f ≤ av a g :=
  expect_le_expect fun x _ => mul_le_mul_of_nonneg_left (h x) (a.lo x)

theorem av_add (f g : V → ℝ) :
    av a (fun x => f x + g x) = av a f + av a g := by
  simp only [av,mul_add,expect_add_distrib]

theorem av_sub (f g : V → ℝ) :
    av a (fun x => f x - g x) = av a f - av a g := by
  simp only [av,mul_sub,expect_sub_distrib]

theorem av_mul (c : ℝ) (f : V → ℝ) :
    av a (fun x => c * f x) = c * av a f := by
  rw [av,av,mul_expect]
  exact expect_congr rfl fun x _ => mul_left_comm _ _ _

theorem av_sum (s : Finset I) (f : V → I → ℝ) :
    av a (fun x => ∑ i ∈ s, f x i) = ∑ i ∈ s, av a (fun x => f x i) := by
  simp only [av,mul_sum,expect_sum_comm]

theorem av_mean [Fintype I] (f : V → I → ℝ) :
    av a (fun x => 𝔼 y, f x y) = 𝔼 y, av a (fun x => f x y) := by
  simp only [av,mul_expect]
  rw [expect_comm]

theorem choose_of_av {f : V → ℝ} {c : ℝ} (h : av a f ≤ c) :
    ∃ x, 0 < v x ∧ f x ≤ c := by
  by_contra! hn
  have he : ∃ x, 0 < a.p x := by
    by_contra! hh
    have hz : (𝔼 x, a.p x) = 0 :=
      expect_eq_zero fun x _ => le_antisymm (hh x) (a.lo x)
    rw [a.mass] at hz
    exact one_ne_zero hz
  have h' : 0 < av a (fun x => f x - c) := by
    obtain ⟨u,hu⟩ := he
    have pos (x : V) (hx : 0 < a.p x) : 0 < a.p x * (f x - c) :=
      mul_pos hx (sub_pos.mpr (hn x (by linarith [a.hi x])))
    apply expect_pos' _ ⟨u,mem_univ _,pos u hu⟩
    intro x _
    rcases (a.lo x).eq_or_lt with hx|hx
    · rw [← hx,zero_mul]
    · exact (pos x hx).le
  rw [av_sub,av_const] at h'
  exact (not_lt.mpr h) (sub_pos.mp h')

/-- Average absolute change before clipping, including a possible test
factor in f. The choice density is bounded by twice the weight cap. -/
theorem av_cut {B C δ : ℝ} (hB : 0 ≤ B) (hv : Box v B)
    {W : V → V → ℝ} (hw : Cut W δ) {f : V → ℝ} (hc : 0 ≤ C) (hf : Box f C) :
    av a (fun x => |𝔼 y, f y * (W x y-1)|) ≤ 2*B*(C*δ) := by
  apply le_trans _ (mul_le_mul_of_nonneg_left (hw C hc f hf) (by positivity : 0 ≤ 2*B))
  rw [av,mul_expect]
  exact expect_le_expect fun x _ => mul_le_mul_of_nonneg_right
    ((a.hi x).trans (by linarith [(hv x).2])) (abs_nonneg _)

end Ramsey.Mass
