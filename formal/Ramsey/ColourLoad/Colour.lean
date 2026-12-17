module
public import Ramsey.ColourLoad.Numbers
public import Ramsey.ColourLoad.Local

/-! # The residual event and the expected cost of repeated colour requirements -/

@[expose] public section
noncomputable section
open Finset Filter Function
open scoped Classical BigOperators
open Ramsey.Guards Ramsey.Triangular
namespace Ramsey.ColourLoad

section
variable {I : Type}

def Same (F : Finset I) (y : I → Bool) (b : Bool) : Prop :=
  ∀ i ∈ F, y i = b

theorem same_reads (F : Finset I) (b : Bool) : Reads F (fun y => mark (Same F y b)) := by
  intro y z h
  apply congrArg mark
  apply propext
  exact forall_congr' fun i => forall_congr' fun hi => by rw [h i hi]

theorem same_product (F : Finset I) (y : I → Bool) (b : Bool) :
    mark (Same F y b) = ∏ i ∈ F, mark (y i = b) := by
  by_cases h : Same F y b
  · rw [mark_of h]
    exact (prod_eq_one fun i hi => mark_of (h _ hi)).symm
  rw [mark_not h]
  unfold Same at h
  push Not at h
  obtain ⟨i,hi,hn⟩ := h
  exact (prod_eq_zero hi (mark_not hn)).symm

theorem same_pin [DecidableEq I] (F D : Finset I) (y z : I → Bool) (b : Bool) :
    Same F (pin D y z) b ↔ Same (F ∩ D) y b ∧ Same (F \ D) z b := by
  constructor
  · intro h
    refine ⟨?_,?_⟩
    · intro i hi
      simpa [pin,(mem_inter.mp hi).2] using h i (mem_inter.mp hi).1
    · intro i hi
      simpa [pin,(mem_sdiff.mp hi).2] using h i (mem_sdiff.mp hi).1
  · rintro ⟨h₁,h₂⟩ i hi
    by_cases h : i ∈ D
    · simpa [pin,h] using h₁ i (mem_inter.mpr ⟨hi,h⟩)
    simpa [pin,h] using h₂ i (mem_sdiff.mpr ⟨hi,h⟩)

variable [Fintype I] [DecidableEq I]

theorem avg_same (F : Finset I) (b : Bool) :
    (𝔼 y, mark (Same F y b)) = two (-(F.card:ℝ)) := by
  let f (i : I) (v : Bool) := if i ∈ F then mark (v = b) else 1
  have hf (y : I → Bool) : mark (Same F y b) = ∏ i, f i (y i) := by
    rw [same_product]
    unfold f
    rw [← prod_filter,show univ.filter (fun i => i ∈ F) = F by ext; simp]
  have ha (i : I) : (𝔼 v, f i v) = if i ∈ F then (1:ℝ)/2 else 1 := by
    by_cases hi : i ∈ F
    · rw [Fintype.expect_eq_sum_div_card,Fintype.sum_bool,Fintype.card_bool]
      cases b <;> norm_num [f,hi]
    simp [f,hi]
  simp_rw [hf,avg_product f,ha]
  rw [← prod_filter,show univ.filter (fun i => i ∈ F) = F by ext; simp,
    prod_const,two_neg,two_nat,one_div,inv_pow]

theorem cond_same (F D : Finset I) (y : I → Bool) (b : Bool) :
    condAvg D y (fun z => mark (Same F z b)) =
      mark (Same (F ∩ D) y b) * two (-((F \ D).card:ℝ)) := by
  simp only [cond_eq,same_pin,mark_and,← mul_expect,avg_same]

end

section
abbrev Data (t r n : ℕ) := Labels (Fin n) t r

variable {t r n : ℕ}

def exposed (P : Plan t r n) (x : Data t r n) (S : Site n) : Finset (Site n) :=
  pairs S ∩ P.expo x

def fresh (P : Plan t r n) (x : Data t r n) (S : Site n) : Finset (Site n) :=
  pairs S \ P.expo x

def Compatible (P : Plan t r n) (x : Data t r n) (y : Paint n) (S : Site n) : Prop :=
  ∃ b, Same (exposed P x S) y b

def monoWeight (P : Plan t r n) (x : Data t r n) (y : Paint n) (S : Site n) : ℝ :=
  (∑ b, mark (Same (exposed P x S) y b)) * two (-edges t + (exposed P x S).card)

theorem pair_inter (S U : Site n) : pairs S ∩ pairs U = pairs (S ∩ U) := by
  ext e
  simp only [pairs,mem_inter,mem_powersetCard,subset_inter_iff]
  tauto

theorem pair_card (S : Site n) : (pairs S).card = S.card.choose 2 :=
  card_powersetCard _ _

theorem pair_bound (S : Site n) : (pairs S).card ≤ S.card^2 := by
  rw [pair_card]; exact Nat.choose_le_pow _ _

theorem exp_inter (P : Plan t r n) (x : Data t r n) (S U : Site n) :
    exposed P x S ∩ pairs U = exposed P x (S ∩ U) := by
  rw [exposed,inter_right_comm,pair_inter,exposed]

theorem mono_nn (P : Plan t r n) (x : Data t r n) (y : Paint n) (S : Site n) :
    0 ≤ monoWeight P x y S :=
  mul_nonneg (sum_nonneg fun _ _ => mark_nonneg _) (two_pos _).le

theorem mono_zero (P : Plan t r n) (x : Data t r n) (y : Paint n) (S : Site n)
    (h : ¬ Compatible P x y S) : monoWeight P x y S = 0 := by
  rw [monoWeight,sum_eq_zero (fun b _ => mark_not (fun hb => h ⟨b,hb⟩)),zero_mul]

theorem mono_reads (P : Plan t r n) (x : Data t r n) (S : Site n) :
    Reads (pairs S) (fun y => monoWeight P x y S) := by
  intro y z he
  change monoWeight P x y S = monoWeight P x z S
  rw [monoWeight,monoWeight]
  congr 1
  exact sum_congr rfl fun b _ =>
    (same_reads (exposed P x S) b).enlarge inter_subset_left y z he

end

section
variable {t r n : ℕ} (P : Plan t r n) (x : Data t r n) (y : Paint n) (S : Site n)

theorem two_colours (f : Bool → ℝ) (h : ∀ b, f b ≤ 1) : (∑ b, f b) ≤ 2 := by
  rw [Fintype.sum_bool]
  linarith [h false,h true]

theorem mono_cap (h : ((exposed P x S).card:ℝ) ≤ (t:ℝ)^2/4) :
    monoWeight P x y S ≤ unitCost t := by
  rw [monoWeight,unitCost]
  exact mul_le_mul (two_colours _ fun _ => mark_unit _)
    (two_mono (add_le_add le_rfl h)) (two_pos _).le (by norm_num)

theorem mono_mean :
    (𝔼 y, monoWeight P x y S) = 2 * two (-edges t) := by
  simp only [monoWeight,← expect_mul,expect_sum_comm,avg_same,sum_const,card_univ,
    Fintype.card_bool,nsmul_eq_mul,Nat.cast_ofNat,mul_assoc,← two_add]
  ring_nf

theorem mono_cond (U : Site n) :
    condAvg (pairs U) y (fun z => monoWeight P x z S) ≤
      two (1 - edges t + (exposed P x (S ∩ U)).card) := by
  let F := exposed P x S
  let D := pairs U
  have hh : ((F \ D).card:ℝ) + ((F ∩ D).card:ℝ) = F.card := by
    exact_mod_cast card_sdiff_add_card_inter F D
  simp only [monoWeight,cond_mul,cond_sum,cond_same,← sum_mul]
  have hc := exp_inter P x S U
  rw [← hc]
  apply le_trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (two_colours _ fun _ => mark_unit _) (two_pos _).le) (two_pos _).le)
  rw [← two_one,← two_add,← two_add]
  apply two_mono
  change 1 + -((F \ D).card:ℝ) + (-edges t + (F.card:ℝ)) ≤
    1 - edges t + ((F ∩ D).card:ℝ)
  linarith

end

section
variable {t r n : ℕ} (P : Plan t r n) (x : Data t r n) (y : Paint n) (S : Site n)

def Bad (z : Paint n) : Prop :=
  ∃ b, Same (pairs S) (pin (P.expo x) y z) b

theorem bad_reads : Reads (fresh P x S) (fun z => mark (Bad P x y S z)) := by
  intro z w he
  unfold Bad
  simp only [same_pin]
  apply congrArg mark
  apply propext
  apply exists_congr
  intro b
  apply and_congr_right
  intro _
  exact forall_congr' fun i => forall_congr' fun hi => by rw [he _ hi]

theorem bad_probability (hs : S.card = t) :
    (𝔼 z, mark (Bad P x y S z)) ≤ monoWeight P x y S := by
  have he (z) : mark (Bad P x y S z) ≤
      ∑ b, mark (Same (pairs S) (pin (P.expo x) y z) b) :=
    mark_cover _ _ fun h => by obtain ⟨b,hb⟩ := h; exact ⟨b,mem_univ _,hb⟩
  apply le_trans (expect_le_expect fun z _ => he z)
  rw [expect_sum_comm]
  have hc := card_sdiff_add_card_inter (pairs S) (P.expo x)
  rw [pair_card,hs] at hc
  have hh : ((pairs S \ P.expo x).card:ℝ) + ((exposed P x S).card:ℝ) = edges t := by
    unfold exposed edges
    exact_mod_cast hc
  simp only [same_pin,mark_and,← mul_expect,avg_same,← sum_mul,monoWeight,exposed]
  apply mul_le_mul_of_nonneg_left _ (sum_nonneg fun _ _ => mark_nonneg _)
  apply two_mono
  unfold exposed at hh
  linarith

end



end Ramsey.ColourLoad
