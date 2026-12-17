module
public import Ramsey.Unary.AdditionsGoal
public import Ramsey.Unary.DeletedLaw

/-! # The vertex equation in small characteristic -/
@[expose] public section
noncomputable section
open Finset Filter Real
open scoped Classical
namespace Ramsey.Unary

namespace Pairs

variable {V : Type} [Fintype V] {ε : ℝ} {R H : V → V → Prop} {k h : ℕ}

lemma solution_small (A : Finset V) (ha : complete H A)
    (hk : k/2 ≤ A.card) : SmallChar H k := by
  intro F _ l _ hl hl'
  have ht : k % l ≤ k / 2 := by
    have hdiv := Nat.div_pos hl' hl
    have hf := Nat.mul_le_mul_left l (show 1 ≤ k/l by omega)
    rw [mul_one] at hf
    have := Nat.mod_add_div k l
    have := Nat.mod_lt k hl
    omega
  obtain ⟨B,hb,hc⟩ := exists_subset_card_eq (ht.trans hk)
  refine ⟨fun v => if v ∈ B then 1 else 0,?_,?_,?_⟩
  · intro v
    by_cases hv : v ∈ B <;> simp [hv]
  · have hv : ((k%l:ℕ):F) + (l:F) * (↑(k/l:ℕ) : F) = k := by
      simpa only [Nat.cast_add,Nat.cast_mul] using congrArg (Nat.cast : ℕ → F) (Nat.mod_add_div k l)
    rw [CharP.cast_eq_zero F l,zero_mul,add_zero] at hv
    rwa [← sum_filter,filter_mem_eq_inter,univ_inter,sum_const,nsmul_eq_mul,mul_one,hc,sub_eq_zero]
  intro u v huv hn
  by_cases hu : u ∈ B
  · have hv : v ∉ B := fun hv => hn (ha u (hb hu) v (hb hv) huv)
    simp [hv]
  simp [hu]

lemma lost_cliques (hl : Loss ε R H) (hb : ¬ SmallChar H k) (hk : k/2 ≤ h) :
    ((cliques R h).card:ℝ)^2 ≤ weight (Fintype.card V) ε * collision (cliques R h) 2 := by
  obtain ⟨_,_,E,hE,he,hdel⟩ := hl
  have hm : Meets (cliques R h) E 2 := by
    intro A ha
    obtain ⟨hA,hr⟩ := mem_filter.mp ha
    have hh : ¬ complete H A := fun h' =>
      hb (solution_small A h' (hk.trans (mem_powersetCard.mp hA).2.ge))
    unfold complete at hh
    push Not at hh
    obtain ⟨u,hu,v,hv,hn,hm⟩ := hh
    have hh' := hdel _ _ (hr u hu v hv hn) hm
    exact ⟨_,hh',he _ hh',insert_subset hu (singleton_subset_iff.mpr hv)⟩
  exact hm.bound.trans (mul_le_mul_of_nonneg_right hE (collision_nn _ _))

variable [LinearOrder V] [Nonempty V]

lemma small_failure {s : ℝ} (hn : h ≤ Fintype.card V)
    (hk : k/2 ≤ h) (hs : 0 ≤ s)
    (hb : ∀ t, 2 ≤ t → t ≤ h → factor (Fintype.card V) h t ≤ s) :
    probability (V:=V) (1/2) (fun R => ¬ ∀ H, Loss ε R H → SmallChar H k) ≤
      (h+1:ℝ) * (2*s + 2*weight (Fintype.card V) ε*s) := by
  let μ := mean (Fintype.card V) h
  have hp : 0 < μ := mul_pos (by exact_mod_cast Nat.choose_pos hn) (by unfold base; positivity)
  let W := weight (Fintype.card V) ε
  have hw : 0 ≤ W := by unfold W weight; positivity
  rw [← half_rate,probability_rate]
  apply le_of_mul_le_mul_right _ (pow_pos hp 2)
  rw [expect_mul]
  have hi (g : Draw V) :
      flag (¬∀ H, Loss ε (graph g) H → SmallChar H k) * μ^2 ≤
        2*(Z h g-μ)^2 + 2*W*D h 2 g := by
    unfold flag
    split
    · rename_i h₀
      push Not at h₀
      obtain ⟨H,hl,hb⟩ := h₀
      have hv : (Z h g)^2 ≤ W*D h 2 g := lost_cliques hl hb hk
      nlinarith [sq_nonneg (2*(Z h g)-μ)]
    · rw [zero_mul]
      exact add_nonneg (by positivity) (mul_nonneg (by positivity) (D_nn ..))
  refine le_trans (expect_le_expect (fun g _ => hi g)) ?_
  rw [expect_add_distrib, ← mul_expect, ← mul_expect]
  have ht := D_bound (V:=V) 2 hs hb
  refine (add_le_add (mul_le_mul_of_nonneg_left ((variance h).trans ht) (by norm_num : (0:ℝ) ≤ 2))
    (mul_le_mul_of_nonneg_left ht (by positivity : 0 ≤ (2:ℝ)*W))).trans ?_
  unfold W μ
  exact le_of_eq (by ring)

end Pairs

end Ramsey.Unary
