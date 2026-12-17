module
public import Ramsey.ColourLoad.Lower

/-! # Integrating the growing moment in reverse order -/

@[expose] public section
noncomputable section
open Finset Filter Function
open scoped Classical BigOperators
open Ramsey.Guards Ramsey.Triangular
namespace Ramsey.ColourLoad

section
variable {t r n : ℕ} {P : Plan t r n} {e U S : Site n}

def fee (P : Plan t r n) (e : Site n) (x : Data t r n) (U S : Site n) : ℝ :=
  two (1 - edges t + P.cost (S ∩ U).card) * mark (P.test S (S ∩ U) e x)

theorem fee_nn (P : Plan t r n) (e : Site n) (x : Data t r n) (U S : Site n) :
    0 ≤ fee P e x U S := mul_nonneg (two_pos _).le (mark_nonneg _)

def labelWalk (P : Plan t r n) (e : Site n) (x : Data t r n) :=
  walk t e (fee P e x)

theorem labelWalk_nn (P : Plan t r n) (e : Site n) (x : Data t r n)
    (p : ℕ) (U : Site n) : 0 ≤ labelWalk P e x p U :=
  walk_nn _ _ (fee_nn P e x) _ _

theorem through_test (ha : Admissible P) (hs : S ∈ grow t e U)
    (x : Data t r n) (y : Paint n) (ho : Ordinary P x y S ∧ e ∈ fresh P x S) :
    P.test S (S ∩ U) e x ∧ ((exposed P x (S ∩ U)).card:ℝ) ≤ P.cost (S ∩ U).card := by
  obtain ⟨⟨hf,hd,he,hc⟩,hp⟩ := ho
  obtain ⟨hS,_,hk⟩ := mem_grow.mp hs
  obtain ⟨hem,hen⟩ := mem_sdiff.mp hp
  exact ha.ordinary x y S hS hf hd he hc e hem hen (S ∩ U) (grow_join hs) inter_subset_left hk

theorem colour_tower (ha : Admissible P) (hs : S ∈ grow t e U)
    (x : Data t r n) (y : Paint n) {g : Paint n → ℝ} {c : ℝ}
    (hg : ∀ z, 0 ≤ g z) (hc : 0 ≤ c)
    (h : ∀ z, condAvg (pairs (U ∪ S)) z g ≤ c) :
    condAvg (pairs U) y (fun z => through P e x z S * g z) ≤ fee P e x U S * c := by
  by_cases ho : ∃ z, Ordinary P x z S ∧ e ∈ fresh P x S
  · obtain ⟨z,hz⟩ := ho
    obtain ⟨ht,hcost⟩ := through_test ha hs x z hz
    rw [fee,mark_of ht,mul_one]
    apply le_trans (cond_mono (fun w => mul_le_mul_of_nonneg_right
      (through_le P e x w S) (hg w)) y)
    apply le_trans (local_tower_le (powersetCard_mono subset_union_left) y
      ((mono_reads P x S).enlarge (powersetCard_mono subset_union_right))
      (fun _ => mono_nn _ _ _ _) h)
    exact mul_le_mul_of_nonneg_right ((mono_cond P x y S U).trans
      (two_mono (add_le_add le_rfl hcost))) hc
  have hz (z) : through P e x z S = 0 := by
    rw [through,mark_not (fun h => ho ⟨z,h⟩),zero_mul]
  simp only [condAvg,hz,zero_mul,Fintype.expect_const]
  exact mul_nonneg (fee_nn _ _ _ _ _) hc

end

section
variable {t r n : ℕ} {P : Plan t r n} {e U S : Site n}

theorem cond_trials (ha : Admissible P) (e : Site n) (x : Data t r n)
    (p : ℕ) (U : Site n) (y : Paint n) :
    condAvg (pairs U) y (fun z => trials P e x z p U) ≤ labelWalk P e x p U := by
  induction p generalizing U y with
  | zero => simp [trials,labelWalk,walk_zero,condAvg]
  | succ p ih =>
    simp only [trials,labelWalk,walk_succ,cond_sum]
    refine sum_le_sum fun S hs => ?_
    exact colour_tower ha hs x y (fun w => trials_nn P e x w p (U ∪ S))
      (labelWalk_nn P e x p (U ∪ S)) (ih (U ∪ S))

theorem avg_trials (ha : Admissible P) (e : Site n) (x : Data t r n) (p : ℕ) (U : Site n) :
    (𝔼 y, trials P e x y p U) ≤ labelWalk P e x p U :=
  mean_le_of_cond (cond_trials ha e x p U)

theorem fee_reads (ha : Admissible P) (hs : S ∈ grow t e U) :
    Reads S (fun x => fee P e x U S) := by
  intro x y h
  obtain ⟨hS,hp,hk⟩ := mem_grow.mp hs
  have he : P.test S (S ∩ U) e x ↔ P.test S (S ∩ U) e y :=
    ⟨ha.local_test S _ e x y hS hp inter_subset_left hk h,
     ha.local_test S _ e y x hS hp inter_subset_left hk (fun i hi => (h i hi).symm)⟩
  simp only [fee,he]

end

section
variable {t r n : ℕ} {P : Plan t r n} {e U S : Site n}

theorem fee_cond (ha : Admissible P) (hs : S ∈ grow t e U) (x : Data t r n) :
    condAvg U x (fun z => fee P e z U S) =
      two (1 - edges t + P.cost (S ∩ U).card) *
        condAvg (S ∩ U) x (fun z => mark (P.test S (S ∩ U) e z)) := by
  have he : condAvg U x (fun z => fee P e z U S) =
      condAvg (S ∩ U) x (fun z => fee P e z U S) := by
    apply expect_congr rfl
    intro y _
    apply fee_reads ha hs
    intro i hi
    by_cases h : i ∈ U <;> simp [pin,h,hi]
  rw [he]
  exact mul_cond (D:=S ∩ U) x (two (1 - edges t + P.cost (S ∩ U).card))
    (fun z => mark (P.test S (S ∩ U) e z))

end

section
variable {t r n : ℕ} {P : Plan t r n} {e U S : Site n}

theorem fee_step (ha : Admissible P) (hs : S ∈ grow t e U) (x : Data t r n) :
    growth t n (S ∩ U).card * condAvg U x (fun z => fee P e z U S) ≤ rate t r := by
  rw [fee_cond ha hs,← mul_assoc]
  obtain ⟨hS,hp,hk⟩ := mem_grow.mp hs
  exact ha.step S (S ∩ U) e x hS hp inter_subset_left hk

theorem fee_total {p : ℕ} (ha : Admissible P) (hp : Prefix t e U p) (x : Data t r n) :
    (∑ S ∈ grow t e U, condAvg U x (fun z => fee P e z U S)) ≤ stepCost t r := by
  apply grow_sum hp _ (rate_pos t r).le
  exact fun S hs => ⟨cond_nonneg (fun _ => fee_nn _ _ _ _ _) _,fee_step ha hs _⟩

end

section
variable {t r n p : ℕ} {P : Plan t r n} {e U : Site n}

theorem cond_labels (a : Large t) (ha : Admissible P) (hp : Prefix t e U p)
    (x : Data t r n) :
    condAvg U x (fun z => labelWalk P e z p U) ≤ (stepCost t r)^p := by
  have := a.labels r
  induction p generalizing U x with
  | zero => simp [labelWalk,walk_zero,condAvg]
  | succ p ih =>
    simp only [labelWalk,walk_succ,cond_sum]
    rw [pow_succ']
    apply le_trans _ (mul_le_mul_of_nonneg_right (fee_total ha hp x)
      (pow_nonneg (stepCost_nn t r) _))
    rw [sum_mul]
    exact sum_le_sum fun S hs => local_tower_le subset_union_left x
      ((fee_reads ha hs).enlarge subset_union_right) (fun _ => fee_nn _ _ _ _ _)
      (ih (hp.more hs))

theorem trial_mean (a : Large t) (ha : Admissible P) (he : e ∈ pairs (univ : Site n)) :
    (𝔼 x, 𝔼 y, trials P e x y t e) ≤ (stepCost t r)^t := by
  have := a.labels r
  apply le_trans (expect_le_expect fun x _ => avg_trials ha e x t e)
  exact mean_le_of_cond (cond_labels a ha (Prefix.start _ he))

theorem penalty_mean (a : Large t) (ha : Admissible P) (hr : 1 ≤ r)
    (hn : (n:ℝ) ≤ two (2*r*t)) : (𝔼 x, 𝔼 y, penalty P x y) ≤ 1/4 := by
  simp only [penalty,← mul_expect,expect_sum_comm]
  apply le_trans _ (a.moment_cost hr hn)
  apply mul_le_mul_of_nonneg_left _ (pow_nonneg (price_pos a.t0).le t)
  apply le_trans (sum_le_sum fun e he => trial_mean a ha he)
  rw [sum_const,nsmul_eq_mul]
  apply mul_le_mul_of_nonneg_right _ (pow_nonneg (stepCost_nn t r) t)
  have hh := pair_bound (univ : Site n)
  rw [card_univ,Fintype.card_fin] at hh
  exact_mod_cast hh

end



end Ramsey.ColourLoad
