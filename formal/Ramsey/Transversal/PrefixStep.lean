module
public import Ramsey.Transversal.Prefix

/-! # A prefix step with no clipping -/
@[expose] public section
noncomputable section
open Finset Real
open scoped Classical BigOperators
namespace Ramsey.Transversal

namespace Trim

variable {I V : Type} [Fintype I] [Fintype V] {m r t K : ℕ} {δ ρ u : ℝ}
  {D : I → I → V → V → Prop} {w : I → V → ℝ} {S : Finset I} {i : I}

variable {W R : I → V → V → ℝ}

lemma one_more (hi : i ∈ S) : erased (S.erase i) = erased S + 1 := by
  have h := card_pos.mpr ⟨_,hi⟩
  have := S.card_le_univ
  unfold erased
  rw [card_erase_of_mem hi]
  omega

namespace Setup
variable (Q : Setup D K r t ρ δ u)
include Q

lemma patch (h : State D S w ρ) (ht : erased S ≤ t) (hi : i ∈ S) (j : I) :
    ∃ A B, j ∈ S.erase i → Patch δ (normalize (w i)) (w j) (D i j) A B := by
  by_cases h' : j ∈ S.erase i
  · have ⟨hne,hj⟩ := mem_erase.mp h'
    obtain ⟨F⟩ := Q.fill i j hne.symm _ _ (Q.local_dist h ht hi) (Q.local_dist h ht hj)
    obtain ⟨hl,hu⟩ := (Q.amount h ht hj).2
    exact ⟨F.W,F.R,fun _ => F.patch (fun x => (h.box j hj x).1)
      (by linarith) hu Q.strict.le⟩
  exact ⟨0,0,fun hx => (h' hx).elim⟩

lemma pick (h : State D S w ρ) (ht : erased S ≤ t) (hi : i ∈ S)
    (H : ∀ j ∈ S.erase i, Patch δ (normalize (w i)) (w j) (D i j) (W j) (R j)) :
    ∃ x, 0 < normalize (w i) x ∧ variation D (S.erase i) w W x ≤ ρ := by
  have hp := Q.local_dist h ht hi
  have hd := Q.strict
  have hk : 1 ≤ (Fintype.card I:ℝ) := by
    exact_mod_cast (card_pos.mpr ⟨i,hi⟩).trans_le S.card_le_univ
  by_contra! bad
  apply Q.accurate.not_ge
  calc
    _ = av (normalize (w i)) (fun _ => ρ) := (av_const hp _).symm
    _ ≤ av (normalize (w i)) (variation D (S.erase i) w W) := by
      refine sum_le_sum fun x _ => ?_
      rcases (hp.2 x).1.eq_or_lt with h0|h0
      · rw [← h0,zero_mul,zero_mul]
      · exact mul_le_mul_of_nonneg_left (bad x h0).le h0.le
    _ ≤ _ := by
      unfold variation
      rw [av_sum]
      apply (sum_budget (by positivity : 0 ≤ 2*1*δ + 2*2*δ + Fintype.card I*(12*δ)) ?_).trans
      · have hl := mul_le_mul_of_nonneg_left hk
          (show 0 ≤ (Fintype.card I:ℝ)*δ by positivity)
        nlinarith only [hl,mul_nonneg (sq_nonneg (Fintype.card I:ℝ)) hd.le]
      intro j hj
      rw [av_add,av_add,av_sum]
      refine add_le_add (add_le_add ((H j hj).cut 1 (by norm_num) _ (fun _ => by simp))
        ((H j hj).cut 2 (by norm_num) _ (Q.smooth h ht (mem_of_mem_erase hj)))) ?_
      exact sum_budget (by positivity) fun l hl => (H j hj).pair_drift (H l hl) hp (D j l) hd.le

lemma advance (h : State D S w ρ) (ht : erased S ≤ t) (hi : i ∈ S) :
    ∃ w', State D (S.erase i) w' ρ := by
  choose W R H using Q.patch h ht hi
  obtain ⟨x,hx,hgood⟩ := Q.pick h ht hi H
  refine ⟨raw w W x,?_,?_,?_,?_⟩
  · intro j hj y
    have hw := h.box j (mem_of_mem_erase hj) y
    refine ⟨(H j hj).raw_pos x y,?_⟩
    apply (mul_le_mul hw.2 ((H j hj).ranges x y).2.1 ((H j hj).ranges x y).1
      (hw.1.trans hw.2)).trans
    rw [cap,cap,one_more hi,pow_succ,div_mul_eq_mul_div]
  · intro j hj
    have hr := (Variation.each hgood hj).1
    simp only [drift,av,mul_one] at hr
    have he := abs_sub_le (mass (raw w W x j)) (mass (w j)) 1
    apply he.trans
    rw [one_more hi,Nat.cast_add,Nat.cast_one,add_mul,one_mul,add_comm _ ρ]
    exact add_le_add hr (h.size j (mem_of_mem_erase hj))
  · intro j hj l hl hjl
    have hr := (abs_le.mp ((Variation.each hgood hj).2.2 l hl)).2
    have hu := h.both j (mem_of_mem_erase hj) l (mem_of_mem_erase hl) hjl
    rw [one_more hi,Nat.cast_add,Nat.cast_one]
    linarith only [hr,hu]
  intro y hy
  have hm := (Q.amount h ht hi).2.1
  apply h.complete (Function.update y i x)
  apply active_step (U := 1) Q.sym (by linarith) H x hx y
  exact ⟨fun j hj => lt_min zero_lt_one (hy.1 j hj),hy.2⟩

lemma prepare (ht : erased S ≤ t) : ∃ w, State D S w ρ := by
  revert ht
  refine strongDownwardInductionOn S (n := Fintype.card I)
    (p := fun T => erased T ≤ t → ∃ w, State D T w ρ) ?_ S.card_le_univ
  intro T ih _ ht
  by_cases h : ∀ i, i ∈ T
  · rw [eq_univ_of_forall h]
    exact ⟨_,Q.initial⟩
  push Not at h
  obtain ⟨j,hj⟩ := h
  have h' : erased (insert j T) ≤ t := le_trans
    (Nat.sub_le_sub_left (card_le_card (subset_insert j T)) _) ht
  obtain ⟨w,hw⟩ := ih (insert j T).card_le_univ (ssubset_insert hj) h'
  simpa only [erase_insert hj] using Q.advance hw h' (mem_insert_self _ _)

end Setup

end Trim
end Ramsey.Transversal
