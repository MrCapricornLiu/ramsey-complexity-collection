module
public import Ramsey.CoreCost.Split

/-! # Exact split into a capped product and an excess exponent -/

@[expose] public section
noncomputable section
open scoped Classical BigOperators
open Function Finset Filter
namespace Ramsey.CoreCost

variable {I V : Type} {S T : Finset I} {π : I → ℕ} {i j : I}
  {W B : Table I V} {m C Z : ℝ} {q : I → V → ℝ} {x : I → V}

def part (q : I → V → ℝ) (W : Table I V) (m : ℝ) (S T : Finset I)
    (π : I → ℕ) (x : I → V) :=
  ∏ i ∈ T, capped q W m x (preceding S T π i) i (x i)

theorem cap_pos (hq : ∀ i v, 0 ≤ q i v) (hW : ∀ i j u v, 0 ≤ W i j u v)
    (m : ℝ) (x : I → V) (U : Finset I) (i : I) (v : V) :
    0 ≤ capped q W m x U i v :=
  mul_nonneg (hq i v) (le_min (by positivity) (prod_nonneg fun _ _ => hW _ _ _ _))

theorem part_pos (hq : ∀ i v, 0 ≤ q i v) (hW : ∀ i j u v, 0 ≤ W i j u v)
    (m : ℝ) (S T : Finset I) (π : I → ℕ) (x : I → V) :
    0 ≤ part q W m S T π x :=
  prod_nonneg fun _ _ => cap_pos hq hW _ _ _ _ _

theorem paid (l m : ℝ) :
    (2:ℝ)^l = (2:ℝ)^max (l-m) 0 * min ((2:ℝ)^m) ((2:ℝ)^l) := by
  rcases le_total l m with h|h
  · rw [max_eq_right (sub_nonpos.mpr h),Real.rpow_zero,one_mul,
      min_eq_right (Real.rpow_le_rpow_of_exponent_le (by norm_num) h)]
  rw [max_eq_left (sub_nonneg.mpr h),
    min_eq_left (Real.rpow_le_rpow_of_exponent_le (by norm_num) h),
    ← Real.rpow_add (by norm_num),sub_add_cancel]

theorem split_one (hl : Live W B x) (m : ℝ) (hi : i ∉ S) (q : I → V → ℝ) :
    q i (x i) * (2:ℝ)^(load (sample B x) S i) =
      (2:ℝ)^max (load (sample B x) S i - m) 0 * capped q W m x S i (x i) := by
  have he : (∏ j ∈ S, W i j (x i) (x j)) = (2:ℝ)^(load (sample B x) S i) := by
    rw [load,Real.rpow_sum_of_pos (by norm_num)]
    exact prod_congr rfl fun j hj => hl.2 i j (by rintro rfl; contradiction)
  rw [capped,he]
  conv_lhs => rw [paid (load (sample B x) S i) m]
  ring

theorem factor (hl : Live W B x) (m : ℝ) (hs : Disjoint S T)
    (hπ : Set.InjOn π ↑T) (q : I → V → ℝ) :
    (∏ i ∈ S ∪ T, q i (x i)) * (2:ℝ)^(mass (sample B x) (S ∪ T)) =
    (∏ i ∈ S, q i (x i)) * (2:ℝ)^(mass (sample B x) S + excess (sample B x) m S T π) *
      part q W m S T π x := by
  have he :
      (∏ i ∈ T, q i (x i)) * (2:ℝ)^(∑ i ∈ T, load (sample B x) (preceding S T π i) i) =
        (2:ℝ)^(excess (sample B x) m S T π) * part q W m S T π x := by
    simp only [excess,part,Real.rpow_sum_of_pos (by norm_num : (0:ℝ)<2),← prod_mul_distrib]
    exact prod_congr rfl fun i hi => split_one hl m (before_ne hs π hi) q
  rw [prod_union hs,split_mass hl.1 hs hπ,
      Real.rpow_add (by norm_num),Real.rpow_add (by norm_num)]
  linear_combination (norm:=ring) (∏ i ∈ S, q i (x i)) * (2:ℝ)^mass (sample B x) S * he

end Ramsey.CoreCost
