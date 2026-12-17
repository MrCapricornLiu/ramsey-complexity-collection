module
public import Ramsey.Exposure.Tail

/-! # Expected deletion from removing every vertex of a forbidden set -/

@[expose] public section
noncomputable section
open scoped Classical BigOperators
open Function Finset Filter Module Submodule
namespace Ramsey.Exposure
open Triangular Guards

variable {t r n k : ℕ} {b D : ℝ}

theorem pack {I : Type} {T : Finset I} {c d : ℝ} {f : I → ℝ}
    (hc : 0 < c) (ht : (T.card:ℝ) ≤ c) (hd : 0 ≤ d) (hf : ∀ i ∈ T, c*f i ≤ d) :
    ∑ i ∈ T, f i ≤ d := by
  apply le_of_mul_le_mul_left _ hc
  rw [mul_sum]
  calc
    _ ≤ ∑ _i ∈ T, d := sum_le_sum hf
    _ = T.card * d := by simp
    _ ≤ _ := mul_le_mul_of_nonneg_right ht hd

theorem subcount (A : Site n) (k : ℕ) {c : ℝ} (hc : (A.card:ℝ) ≤ c) :
    ((A.powersetCard k).card:ℝ) ≤ c^k := by
  rw [card_powersetCard]
  exact (show ((A.card.choose k):ℝ) ≤ (A.card:ℝ)^k by exact_mod_cast Nat.choose_le_pow _ _).trans
    (pow_le_pow_left₀ (by positivity) hc _)

theorem discard_count (p : Setup t r n b) (x : Labels (Fin n) t r) :
    ((discard b x).card:ℝ) ≤ ∑ k ∈ range t, ∑ J ∈ univ.powersetCard (k+1),
      (t:ℝ) * mark (forbidden b J x) := by
  let F := univ.filter fun J : Site n => forbidden b J x
  have he {J : Site n} (hj : J ∈ F) : 1 ≤ J.card ∧ J.card ≤ t :=
    ⟨(mem_filter.mp hj).2.1,p.short_card (mem_filter.mp hj).2.2.1⟩
  have h : (discard b x).card ≤ ∑ J ∈ F, J.card := card_biUnion_le (t:=id)
  have ha : ((discard b x).card:ℝ) ≤ ∑ J ∈ F, (J.card:ℝ) := by exact_mod_cast h
  apply ha.trans
  have hm (J : Site n) (hj : J ∈ F) : J.card-1 ∈ range t :=
    mem_range.mpr (by have := he hj; omega)
  rw [← sum_fiberwise_of_maps_to (g:=fun J : Site n => J.card-1) hm]
  apply sum_le_sum
  intro k _
  have hs : (F.filter fun J => J.card-1 = k) ⊆ univ.powersetCard (k+1) := by
    intro J hJ
    obtain ⟨hf,hk⟩ := mem_filter.mp hJ
    exact mem_powersetCard.mpr ⟨subset_univ _,by have := he hf; omega⟩
  apply le_trans _ (sum_le_sum_of_subset_of_nonneg (f:=fun J => (t:ℝ) * mark (forbidden b J x))
    hs (fun _ _ _ => mul_nonneg (by positivity) (mark_nonneg _)))
  apply sum_le_sum
  intro J hJ
  have hf := (mem_filter.mp hJ).1
  rw [mark_of (mem_filter.mp hf).2,mul_one]
  exact_mod_cast (he hf).2

theorem deletion (p : Setup t r n b) (hb : RankBounds t D)
    (hD : D*r*(bits t)^2 ≤ b/4) :
    (𝔼 x : Labels (Fin n) t r, ((discard b x).card:ℝ)) ≤ (n:ℝ) / (t:ℝ)^3 := by
  apply (expect_le_expect (fun x _ => discard_count p x)).trans
  simp_rw [expect_sum_comm,← mul_expect]
  apply (le_div_iff₀ (pow_pos p.tpos 3)).mpr
  rw [mul_comm,mul_sum]
  apply pack p.tpos (by rw [card_range]) p.npos.le
  intro k _
  rw [mul_sum,mul_sum]
  apply pack (pow_pos p.npos (k+1))
    (subcount univ (k+1) (by simp)) p.npos.le
  intro J hJ
  have hj := (mem_powersetCard.mp hJ).2
  have h := forbidden_tail p hb hD J (by omega)
  rw [hj,Nat.add_sub_cancel] at h
  set M := 𝔼 x : Labels (Fin n) t r, mark (forbidden b J x)
  have hm : 0 ≤ M := expect_nonneg fun _ _ => mark_nonneg _
  calc
    _ = (n:ℝ) * ((n:ℝ)^k * (t:ℝ)^5 * M) := by rw [pow_succ (n:ℝ) k]; ring
    _ ≤ (n:ℝ) * ((n:ℝ)^k * (t:ℝ)^6 * M) := by
      have := p.one_t
      gcongr
      norm_num
    _ ≤ _ := (mul_le_mul_of_nonneg_left h p.npos.le).trans_eq (mul_one _)

end Ramsey.Exposure
