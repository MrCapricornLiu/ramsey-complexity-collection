module
public import Ramsey.Exposure.Slots

/-! # A sum over all placements as the local certificate -/

@[expose] public section
noncomputable section
open scoped Classical BigOperators
open Function Finset Filter Module Submodule
namespace Ramsey.Exposure
open Triangular Guards

variable {t r n : ℕ} {J : Site n} {D : ℝ}

def part (σ : J ↪ Fin t) (x : Labels (Fin n) t r) : ℝ :=
  𝔼 y, weight univ (fill σ x y)

def L (J : Site n) (x : Labels (Fin n) t r) : ℝ := ∑ σ : J ↪ Fin t, part σ x

theorem part_nn (σ : J ↪ Fin t) (x : Labels (Fin n) t r) : 0 ≤ part σ x :=
  expect_nonneg fun _ _ => w_nn _ _

theorem L_nn (J : Site n) (x : Labels (Fin n) t r) : 0 ≤ L J x :=
  sum_nonneg fun _ _ => part_nn _ _

theorem part_le (σ : J ↪ Fin t) (x : Labels (Fin n) t r) : part σ x ≤ L J x :=
  single_le_sum (f:=fun e => part e x) (fun _ _ => part_nn _ _) (mem_univ σ)

theorem L_congr {x y : Labels (Fin n) t r} (he : ∀ i ∈ J, x i = y i) : L J x = L J y := by
  refine sum_congr rfl fun σ _ => expect_congr rfl fun w _ => ?_
  rw [fill_congr he]

theorem number (J : Site n) (t : ℕ) :
    (Fintype.card (J ↪ Fin t) : ℝ) ≤ (t:ℝ)^J.card := by
  have h := Fintype.card_le_of_injective (fun e : J ↪ Fin t => (e : J → Fin t))
    Embedding.coe_injective
  rw [Fintype.card_fun,Fintype.card_fin,Fintype.card_coe] at h
  exact_mod_cast h

theorem mix_part (ht : 2 ≤ t) (A : Site n) (σ : J ↪ Fin t) (x : Labels (Fin n) t r) :
    condAvg A x (part σ) = part (narrow A σ) x := by
  have := label_ne ht r
  unfold part
  exact slot_avg A σ x (weight univ)

theorem projection (ht : 2 ≤ t) (A J : Site n) (x : Labels (Fin n) t r) :
    condAvg A x (L J) ≤ (t:ℝ)^J.card * L (J ∩ A) x := by
  unfold L
  rw [avg_sum A x univ (fun σ : J ↪ Fin t => part σ)]
  calc
    _ ≤ ∑ _σ : J ↪ Fin t, L (J ∩ A) x := by
      apply sum_le_sum
      intro σ _
      rw [mix_part ht]
      exact part_le (narrow A σ) x
    _ = (Fintype.card (J ↪ Fin t):ℝ) * L (J ∩ A) x := by simp
    _ ≤ _ := mul_le_mul_of_nonneg_right (number J t) (L_nn _ _)

theorem L_empty (hb : RankBounds t D) (hr : 2 ≤ r) (x : Labels (Fin n) t r) :
    L ∅ x ≤ two (D*r*(bits t)^2) := by
  have he (σ : ↥(∅ : Site n) ↪ Fin t) (y : Labels (Fin t) t r) : fill σ x y = y := by
    funext z
    refine open_slot σ x y ?_
    rintro ⟨i,_⟩
    exact notMem_empty _ i.property
  have h : (Fintype.card (↥(∅ : Site n) ↪ Fin t):ℝ) ≤ 1 := by simp
  calc
    _ ≤ ∑ _σ : ↥(∅ : Site n) ↪ Fin t, two (D*r*(bits t)^2) := by
      apply sum_le_sum
      intro σ _
      unfold part
      simp_rw [he]
      exact hb.mass _ hr _ _ (by simp)
    _ ≤ _ := by
      rw [sum_const,card_univ,nsmul_eq_mul]
      exact (mul_le_mul_of_nonneg_right h (nn _)).trans_eq (one_mul _)

theorem L_mean (hb : RankBounds t D) (ht : 2 ≤ t) (hr : 2 ≤ r) (J : Site n) :
    (𝔼 x : Labels (Fin n) t r, L J x) ≤ (t:ℝ)^J.card * two (D*r*(bits t)^2) := by
  have := label_ne ht r
  let x : Labels (Fin n) t r := Classical.choice inferInstance
  have eq : condAvg ∅ x (L J) = 𝔼 y : Labels (Fin n) t r, L J y := by
    rw [avg_eq]
    exact expect_congr rfl fun _ _ => rfl
  rw [← eq]
  apply (projection ht ∅ J x).trans
  rw [inter_empty]
  exact mul_le_mul_of_nonneg_left (L_empty hb hr x) (by positivity)

end Ramsey.Exposure
