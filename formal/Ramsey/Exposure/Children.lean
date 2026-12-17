module
public import Ramsey.Exposure.Deletion
public import Ramsey.Exposure.Cover

/-! # Counting choices for the prescribed and the fresh parts -/

@[expose] public section
noncomputable section
open scoped Classical BigOperators
open Function Finset Filter Module Submodule
namespace Ramsey.Exposure
open Triangular Guards

variable {t r n : ℕ} {b c : ℝ} {A S X : Site n}

/-- The old part contains a pair. Both size indices run over t
possibilities. The empty fresh part is included. -/
def children (t : ℕ) (A : Site n) (f : Site n → ℝ) :=
  ∑ i ∈ range t, ∑ j ∈ range t, ∑ R ∈ A.powersetCard (i+2),
    ∑ F ∈ (univ \ A).powersetCard j, f (R ∪ F)

theorem child_le {Q : Site n} (h₁ : 2 ≤ (Q ∩ A).card) (h₂ : Q.card ≤ t)
    (f : Site n → ℝ) (hf : ∀ Q, 0 ≤ f Q) : f Q ≤ children t A f := by
  let R := Q ∩ A
  let F := Q \ A
  change 2 ≤ R.card at h₁
  have he : F.card + R.card = Q.card := card_sdiff_add_card_inter Q A
  have hr : R ∈ A.powersetCard (R.card-2+2) :=
    mem_powersetCard.mpr ⟨inter_subset_right,by omega⟩
  have hg : F ∈ (univ \ A).powersetCard F.card := by
    refine mem_powersetCard.mpr ⟨?_,rfl⟩
    intro i hi
    exact mem_sdiff.mpr ⟨mem_univ _,(mem_sdiff.mp hi).2⟩
  have hi : R.card-2 ∈ range t := mem_range.mpr (by omega)
  have hj : F.card ∈ range t := mem_range.mpr (by omega)
  unfold children
  apply le_trans _ (single_le_sum (fun _ _ => sum_nonneg fun _ _ => sum_nonneg fun _ _ =>
    sum_nonneg fun _ _ => hf _) hi)
  apply le_trans _ (single_le_sum (fun _ _ => sum_nonneg fun _ _ => sum_nonneg fun _ _ => hf _) hj)
  apply le_trans _ (single_le_sum (fun _ _ => sum_nonneg fun _ _ => hf _) hr)
  have eq : R ∪ F = Q := by unfold R F; rw [union_comm,sdiff_union_inter]
  exact (show f Q ≤ f (R ∪ F) by rw [eq]).trans (single_le_sum
    (f:=fun B => f (R ∪ B)) (fun _ _ => hf _) hg)

theorem count_children (p : Setup t r n b) (ha : A.card ≤ 2*t)
    (hc : 0 ≤ c) (f : Site n → ℝ)
    (h : ∀ Q, 2 ≤ (Q ∩ A).card →
      (n:ℝ)^(Q \ A).card * (t:ℝ)^(2*(Q ∩ A).card+2) * f Q ≤ c) :
    children t A f ≤ c := by
  have ha' : (A.card:ℝ) ≤ (t:ℝ)^2 := by
    exact_mod_cast ha.trans (show 2*t ≤ t^2 by nlinarith [p.ht])
  have hn : ((univ \ A).card:ℝ) ≤ n := by
    exact_mod_cast (card_le_univ _).trans (by simp)
  unfold children
  apply pack p.tpos (by rw [card_range]) hc
  intro i _
  rw [mul_sum]
  apply pack p.tpos (by rw [card_range]) hc
  intro j _
  rw [mul_sum,mul_sum]
  apply pack (pow_pos (pow_pos p.tpos 2) (i+2)) (subcount _ _ ha') hc
  intro R hr
  rw [mul_sum,mul_sum,mul_sum]
  apply pack (pow_pos p.npos j) (subcount _ _ hn) hc
  intro F hf
  obtain ⟨hR,cr⟩ := mem_powersetCard.mp hr
  obtain ⟨hF,cf⟩ := mem_powersetCard.mp hf
  have hd : Disjoint F A := disjoint_sdiff.symm.mono_left hF
  have h₁ : (R ∪ F) ∩ A = R := by
    rw [union_inter_distrib_right,inter_eq_left.mpr hR,
      disjoint_iff_inter_eq_empty.mp hd,union_empty]
  have h₂ : (R ∪ F) \ A = F := by
    rw [union_sdiff_distrib,sdiff_eq_empty_iff_subset.mpr hR,
      sdiff_eq_self_of_disjoint hd,empty_union]
  have hq := h (R ∪ F) (by rw [h₁,cr]; omega)
  rw [h₁,h₂,cr,cf,pow_add,pow_mul] at hq
  convert hq using 1
  ring

theorem children_avg (A : Site n) (x : Labels (Fin n) t r)
    (f : Site n → Labels (Fin n) t r → ℝ) (c : ℝ) :
    c * condAvg A x (fun y => children t A (fun Q => f Q y)) =
      children t A (fun Q => c * condAvg A x (f Q)) := by
  unfold children condAvg
  simp_rw [expect_sum_comm,mul_sum]

end Ramsey.Exposure
