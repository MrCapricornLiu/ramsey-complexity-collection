module
public import Ramsey.ColourLoad.Colour

/-! # From small loads to a completion and the expected exceptional load -/

@[expose] public section
noncomputable section
open Finset Filter Function
open scoped Classical BigOperators
open Ramsey.Guards Ramsey.Triangular
namespace Ramsey.ColourLoad

section
variable {t r n : ℕ}

def allSets (t n : ℕ) : Finset (Site n) := univ.powersetCard t

@[simp] theorem mem_allSets {S : Site n} : S ∈ allSets t n ↔ S.card = t := by
  simp [allSets]

def Ordinary (P : Plan t r n) (x : Data t r n) (y : Paint n) (S : Site n) : Prop :=
  free x S ∧ Disjoint S (P.drop x y) ∧ ¬ P.error x S ∧ Compatible P x y S

def through (P : Plan t r n) (e : Site n) (x : Data t r n) (y : Paint n) (S : Site n) : ℝ :=
  mark (Ordinary P x y S ∧ e ∈ fresh P x S) * monoWeight P x y S

def load (P : Plan t r n) (e : Site n) (x : Data t r n) (y : Paint n) : ℝ :=
  ∑ S ∈ allSets t n, through P e x y S

def exceptionCost (P : Plan t r n) (x : Data t r n) (y : Paint n) : ℝ :=
  ∑ S ∈ allSets t n, mark (P.error x S) * monoWeight P x y S

def active (P : Plan t r n) (x : Data t r n) (y : Paint n) : Finset (Site n) :=
  (allSets t n).filter fun S => free x S ∧ Disjoint S (P.drop x y)

theorem through_nn (P : Plan t r n) (e : Site n) (x : Data t r n) (y : Paint n) (S : Site n) :
    0 ≤ through P e x y S := mul_nonneg (mark_nonneg _) (mono_nn _ _ _ _)

theorem exception_nn (P : Plan t r n) (x : Data t r n) (y : Paint n) :
    0 ≤ exceptionCost P x y :=
  sum_nonneg fun _ _ => mul_nonneg (mark_nonneg _) (mono_nn _ _ _ _)

theorem through_le (P : Plan t r n) (e : Site n) (x : Data t r n) (y : Paint n) (S : Site n) :
    through P e x y S ≤ monoWeight P x y S :=
  mul_le_of_le_one_left (mono_nn _ _ _ _) (mark_unit _)

end

section
variable {t r n : ℕ} {P : Plan t r n} {x : Data t r n} {y : Paint n}
    {S : Site n}

theorem Ordinary.cost_bound (h : Ordinary P x y S) (ha : Admissible P) (hs : S.card = t) :
    monoWeight P x y S ≤ unitCost t := by
  obtain ⟨hf,hd,he,hc⟩ := h
  exact mono_cap P x y S (ha.cap _ _ _ hs hf hd he hc)

theorem through_bound (ha : Admissible P) (hs : S.card = t) (e : Site n)
    (x : Data t r n) (y : Paint n) : through P e x y S ≤ unitCost t := by
  by_cases h : Ordinary P x y S ∧ e ∈ fresh P x S
  · exact (through_le _ _ _ _ _).trans (h.1.cost_bound ha hs)
  rw [through,mark_not h,zero_mul]
  exact (unitCost_pos _).le

theorem active_single (a : Large t) (ha : Admissible P)
    (hex : exceptionCost P x y ≤ budget t) (hs : S ∈ active P x y) :
    monoWeight P x y S ≤ budget t := by
  obtain ⟨hs,hf,hd⟩ := mem_filter.mp hs
  by_cases he : P.error x S
  · apply le_trans _ hex
    apply le_trans _ (single_le_sum (f:=fun S => mark (P.error x S) * monoWeight P x y S)
      (fun _ _ => mul_nonneg (mark_nonneg _) (mono_nn _ _ _ _)) hs)
    rw [mark_of he,one_mul]
  by_cases hc : Compatible P x y S
  · have ho : Ordinary P x y S := ⟨hf,hd,he,hc⟩
    exact (ho.cost_bound ha (mem_allSets.mp hs)).trans a.unit_le
  rw [mono_zero _ _ _ _ hc]
  exact (budget_pos a.t0).le

end

section
variable {t r n : ℕ} {P : Plan t r n} {x : Data t r n} {y : Paint n}

theorem active_per_pair (e : Site n) (S : Site n) (hs : S ∈ active P x y) :
    mark (e ∈ fresh P x S) * monoWeight P x y S ≤
      through P e x y S + mark (P.error x S) * monoWeight P x y S := by
  by_cases he : P.error x S
  · rw [mark_of he,one_mul]
    exact le_add_of_nonneg_of_le (through_nn _ _ _ _ _)
      (mul_le_of_le_one_left (mono_nn _ _ _ _) (mark_unit _))
  rw [mark_not he,zero_mul,add_zero,through]
  by_cases hc : Compatible P x y S
  · obtain ⟨_,hf,hd⟩ := mem_filter.mp hs
    have ho : Ordinary P x y S := ⟨hf,hd,he,hc⟩
    rw [mark_and,mark_of ho,one_mul]
  rw [mono_zero _ _ _ _ hc,mul_zero,mul_zero]

theorem active_coord (e : Site n)
    (hl : load P e x y ≤ budget t) (hex : exceptionCost P x y ≤ budget t) :
    (∑ S ∈ active P x y, mark (e ∈ fresh P x S) * monoWeight P x y S) ≤ 2*budget t := by
  apply le_trans (sum_le_sum fun S hs => active_per_pair e S hs)
  apply le_trans (sum_le_sum_of_subset_of_nonneg
    (show active P x y ⊆ allSets t n from filter_subset _ _)
    (fun _ _ _ => add_nonneg (through_nn _ _ _ _ _) (mul_nonneg (mark_nonneg _)
      (mono_nn _ _ _ _))))
  rw [sum_add_distrib,two_mul]
  exact add_le_add hl hex

end

section
variable {t r n : ℕ} {P : Plan t r n} {x : Data t r n} {y : Paint n}

theorem sparse_active (a : Large t) (ha : Admissible P)
    (hl : ∀ e ∈ pairs (univ : Site n), load P e x y ≤ budget t)
    (hex : exceptionCost P x y ≤ budget t) :
    Sparse (Bad P x y) (fresh P x) (monoWeight P x y) (active P x y) := by
  refine ⟨mono_nn _ _ _,fun S hs => (active_single a ha hex hs).trans a.budget_small,?_,?_⟩
  · intro S hs
    have hle : (fresh P x S).card ≤ t^2 := by
      have h := pair_bound S
      rw [mem_allSets.mp (mem_filter.mp hs).1] at h
      exact (card_le_card sdiff_subset).trans h
    have hin (e) (he : e ∈ fresh P x S) : e ∈ pairs (univ : Site n) :=
      powersetCard_mono (subset_univ S) (mem_sdiff.mp he).1
    apply le_trans (around_from_coords _ _ (mono_nn P x y) S
      (fun e he => active_coord e (hl e (hin e he)) hex))
    apply le_trans _ a.all_small
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hle)
      (mul_nonneg (by norm_num) (budget_pos a.t0).le)
  exact independent_family (fun S _ => bad_reads P x y S)
    (fun S hs => bad_probability P x y S (mem_allSets.mp (mem_filter.mp hs).1))

end

section
variable {t r n : ℕ} {P : Plan t r n} {x : Data t r n} {y : Paint n}

theorem finish_of (a : Large t) (ha : Admissible P)
    (hd : ((P.drop x y).card:ℝ) ≤ (n:ℝ)/(t:ℝ)^2)
    (hl : ∀ e ∈ pairs (univ : Site n), load P e x y ≤ budget t)
    (hex : exceptionCost P x y ≤ budget t) : Finish t r n := by
  obtain ⟨z,hz⟩ := (sparse_active a ha hl hex).exists_avoid
  refine ⟨x,univ \ P.drop x y,pin (P.expo x) y z,?_,?_⟩
  · have hh := card_sdiff_add_card_eq_card (subset_univ (P.drop x y))
    rw [card_univ,Fintype.card_fin] at hh
    have hcast : ((univ \ P.drop x y).card:ℝ) + (P.drop x y).card = n := by exact_mod_cast hh
    rw [mul_sub,mul_one,← div_eq_mul_one_div]
    linarith
  · intro S hs hc hf b
    have hdis : Disjoint S (P.drop x y) :=
      disjoint_left.mpr fun _ hi => (mem_sdiff.mp (hs hi)).2
    have he : S ∈ active P x y :=
      mem_filter.mpr ⟨mem_allSets.mpr hc,hf,hdis⟩
    by_contra! hn
    exact hz S he ⟨b,hn⟩

theorem exception_mean (ha : Admissible P) :
    (𝔼 x, 𝔼 y, exceptionCost P x y) ≤ 2/(t:ℝ)^6 := by
  simp only [exceptionCost,expect_sum_comm,← mul_expect,mono_mean,← expect_mul,
    ← sum_mul]
  have he := mul_le_mul_of_nonneg_left ha.rare (show (0:ℝ)≤2 by norm_num)
  rw [mul_left_comm,div_eq_mul_one_div (2:ℝ)]
  exact he

end



end Ramsey.ColourLoad
