module
public import Ramsey.Exposure.Scale
public import Ramsey.Exposure.Pairs

/-! # Keeping the marginal rank loss small away from a short exceptional set -/

@[expose] public section
noncomputable section
open scoped Classical BigOperators
open Function Finset Filter Module Submodule
namespace Ramsey.Exposure
open Triangular Guards

variable {t r n : ℕ} {b : ℝ} {x : Labels (Fin n) t r} {S X : Site n}

theorem total_loss (ht : 0 < (t:ℝ)) (hr : regular x S) :
    (g x S:ℝ) ≤ 32*r*Real.sqrt t := by
  let a (l : Fin r) := nullity (row x l) S
  let c (l : Fin r) := nullity (col x l) S
  have hb : ∑ l, ((a l:ℝ)^2 + (c l:ℝ)^2) ≤ 256*r*t := by
    unfold regular at hr
    unfold a c
    exact_mod_cast hr
  have hpt (l : Fin r) :
      32*Real.sqrt t * ((a l:ℝ)+c l) ≤ (a l:ℝ)^2+(c l:ℝ)^2 + 512*t := by
    nlinarith [sq_nonneg ((a l:ℝ)-16*Real.sqrt t),sq_nonneg ((c l:ℝ)-16*Real.sqrt t),
      Real.sq_sqrt ht.le]
  have he : (g x S:ℝ) = ∑ l, ((a l:ℝ)+c l) := by unfold g a c; push_cast; rfl
  apply le_of_mul_le_mul_left _ (mul_pos (by norm_num : (0:ℝ)<32) (Real.sqrt_pos_of_pos ht))
  rw [he,mul_sum]
  apply (sum_le_sum fun l _ => hpt l).trans
  rw [sum_add_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
  have he' : 32*Real.sqrt t*(32*r*Real.sqrt t) = 1024*(r:ℝ)*t := by
    calc
      _ = 1024*(r:ℝ)*(Real.sqrt t)^2 := by ring
      _ = _ := by rw [Real.sq_sqrt ht.le]
  rw [he']
  linarith only [hb,show 0 ≤ (r:ℝ)*t by positivity]

theorem nucleus (p : Setup t r n b) (hr : regular x S) (hx : X.card ≤ t/512) :
    ∃ A : Site n, X ⊆ A ∧ A ⊆ X ∪ S ∧ 8*A.card ≤ t ∧
      ∀ J ⊆ A, ∀ Y ⊆ S, Disjoint A Y →
        8*((g x (J ∪ Y):ℝ)-g x J) ≤ (r:ℝ)*Y.card := by
  let score (P : Site n) := 8*(g x (X ∪ P):ℝ) - (r:ℝ)*P.card
  obtain ⟨P,hp,hm⟩ := S.powerset.exists_max_image score (powerset_nonempty _)
  have hs := mem_powerset.mp hp
  let A := X ∪ P
  have hA : A ⊆ X ∪ S := union_subset_union_right hs
  have hP : P ⊆ A := subset_union_right
  have hg : (g x A:ℝ) ≤ g x S + 2*(r:ℝ)*X.card := by
    have h := g_mono x hA
    rw [union_comm] at h
    exact_mod_cast h.trans (g_inc x S X)
  have hb : (P.card:ℝ) ≤ 256*Real.sqrt t + 16*X.card := by
    have h₁ := hm ∅ (empty_mem_powerset _)
    unfold score at h₁
    rw [union_empty,card_empty,Nat.cast_zero,mul_zero,sub_zero] at h₁
    change _ ≤ 8*(g x A:ℝ) - _ at h₁
    apply le_of_mul_le_mul_left _ p.rpos
    linarith only [h₁,Nat.cast_nonneg (α:=ℝ) (g x X),hg,total_loss p.tpos hr]
  have small : 8*A.card ≤ t := by
    have h₁ : 512*(X.card:ℝ) ≤ t := by
      exact_mod_cast (Nat.mul_le_mul_left 512 hx).trans (Nat.mul_div_le _ _)
    have h₂ : (A.card:ℝ) ≤ (X.card:ℝ) + P.card := by exact_mod_cast card_union_le X P
    have h₃ : 100000000 * Real.sqrt t ≤ t := by
      nlinarith only [p.root_lb,Real.sq_sqrt p.tpos.le,Real.sqrt_nonneg (t:ℝ)]
    have h₄ : 8*(A.card:ℝ) ≤ t := by linarith only [h₁,h₂,h₃,hb,p.tpos]
    exact_mod_cast h₄
  refine ⟨A,subset_union_left,hA,small,?_⟩
  intro J hJ Y hY hd
  have h₁ := hm (P ∪ Y) (mem_powerset.mpr (union_subset hs hY))
  unfold score at h₁
  rw [← union_assoc,card_union_of_disjoint (hd.mono_left hP),Nat.cast_add] at h₁
  have h₂ := g_super x A (J ∪ Y)
  rw [← union_assoc,union_eq_left.mpr hJ,inter_union_distrib_left,
    inter_eq_right.mpr hJ,disjoint_iff_inter_eq_empty.mp hd,union_empty] at h₂
  have h₃ : (g x A:ℝ) + g x (J ∪ Y) ≤ (g x (A ∪ Y):ℝ) + g x J := by exact_mod_cast h₂
  change 8*(g x (A ∪ Y):ℝ) - _ ≤ 8*(g x A:ℝ) - _ at h₁
  linarith only [h₁,h₃]

end Ramsey.Exposure
