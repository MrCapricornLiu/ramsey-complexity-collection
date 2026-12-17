module
public import Ramsey.CorePartition.Edges
public import Ramsey.CorePartition.Collision

/-! # Four-edge moments on distinct groups and repeated-group error -/

@[expose] public section
noncomputable section
open scoped Classical BigOperators
open Finset
namespace Ramsey.CorePartition

open CoreCost CoreLocal

variable {I G : Type} {g : I → G}

def coinValue (D : I → I → ℝ) (i j : I) (f : ℝ → ℝ) :=
  defer (D i j) * f 1 + (1 - defer (D i j)) * f 0

theorem diagonal_free [Fintype G] {R : G → G → ℝ} {D : I → I → ℝ}
    (hR : Block R) (hD : ∀ i j, g i ≠ g j → R (g i) (g j) = D i j)
    {i j l r : I} (hd : Distinct4 (g i) (g j) (g l) (g r))
    (f₁ f₂ f₃ f₄ : ℝ → ℝ) :
    independent (coin R) (fun z =>
      f₁ (reserved g (drawn z) i j) * f₂ (reserved g (drawn z) j l) *
      f₃ (reserved g (drawn z) l r) * f₄ (reserved g (drawn z) r i)) =
      coinValue D i j f₁ * coinValue D j l f₂ * coinValue D l r f₃ * coinValue D r i f₄ := by
  have he := edge_distinct hd
  obtain ⟨hij,_,hir,hjl,_,hlr⟩ := hd
  simp only [reserved_eval _ _ hij,reserved_eval _ _ hjl,
    reserved_eval _ _ hlr,reserved_eval _ _ hir.symm]
  rw [(coin_law hR).of_distinct4 he (fun a b c d =>
    f₁ (flag (a = true)) * f₂ (flag (b = true)) *
    f₃ (flag (c = true)) * f₄ (flag (d = true)))]
  unfold coinValue
  rw [← coin_mean hR hD hij,← coin_mean hR hD hjl,
    ← coin_mean hR hD hlr,← coin_mean hR hD hir.symm]
  simp only [mul_assoc]
  simp only [sum_mul]
  simp only [mul_sum]
  refine sum_congr rfl fun a _ => sum_congr rfl fun b _ =>
    sum_congr rfl fun c _ => sum_congr rfl fun d _ => ?_
  ring

theorem grouped_estimate [Fintype I] [Nonempty I] {X Y : Type} [Fintype X] [Fintype Y]
    {P : X → Y → ℝ} (hp : ProductLaw P) {ω : ℝ} (hc : ∀ i, (𝔼 j, flag (g i = g j)) ≤ ω)
    (f : (X → Y) → I → I → I → I → ℝ) (b : I → I → I → I → ℝ)
    (hf : ∀ z i j l r, |f z i j l r| ≤ 1) (hb : ∀ i j l r, |b i j l r| ≤ 1)
    (he : ∀ i j l r, Distinct4 (g i) (g j) (g l) (g r) →
      independent P (fun z => f z i j l r) = b i j l r) :
    independent P (fun z => 𝔼 i, 𝔼 j, 𝔼 l, 𝔼 r, f z i j l r) ≤
      (𝔼 i, 𝔼 j, 𝔼 l, 𝔼 r, b i j l r) + 12 * ω := by
  have h (i j l r : I) :
      independent P (fun z => f z i j l r) ≤
        b i j l r + 2 * flag (¬ Distinct4 (g i) (g j) (g l) (g r)) := by
    by_cases hd : Distinct4 (g i) (g j) (g l) (g r)
    · rw [he i j l r hd]
      simp [flag,hd]
    refine (hp.mean (a:=1) fun z => (le_abs_self _).trans (hf z i j l r)).trans ?_
    simp only [flag,ite_eq_left hd,mul_one]
    linarith only [(abs_le.mp (hb i j l r)).1]
  simp only [independent_expect]
  refine (expect_le_expect fun i _ => expect_le_expect fun j _ =>
    expect_le_expect fun l _ => expect_le_expect fun r _ => h i j l r).trans ?_
  simp only [expect_add_distrib,← mul_expect]
  exact add_le_add le_rfl ((mul_le_mul_of_nonneg_left (group_collision hc)
    (by norm_num : (0:ℝ) ≤ 2)).trans_eq (by ring))

end Ramsey.CorePartition
