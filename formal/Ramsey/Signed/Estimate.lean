module
public import Ramsey.Signed.Parts

/-! # Summing the nonempty components by their covering matchings -/

@[expose] public section
noncomputable section
open Finset Filter Function
open scoped Classical BigOperators
open Ramsey.Guards (mark mark_of mark_not mark_nonneg mark_and mark_mono mark_union
  mark_all mark_sum avg_product avg_update)
namespace Ramsey.Signed

section
variable {r n κ : ℕ}

def touches (M : Finset (Edge r)) : Finset (Edge r) :=
  ((center M) ×ˢ univ) ∪ (univ ×ˢ (center M))

theorem mem_touches {M : Finset (Edge r)} {e : Edge r} :
    e ∈ touches M ↔ e.1 ∈ center M ∨ e.2 ∈ center M := by
  simp [touches]

theorem touches_card (M : Finset (Edge r)) : (touches M).card ≤ r*(4*M.card) := by
  apply le_trans (card_union_le _ _)
  rw [card_product,card_product,card_univ,Fintype.card_fin]
  apply le_trans (Nat.add_le_add (Nat.mul_le_mul_right _ (center_card M))
    (Nat.mul_le_mul_left _ (center_card M)))
  exact le_of_eq (by ring)

theorem touches_options (s : Scale r n κ) (M : Finset (Edge r)) :
    ((touches M).powerset.card:ℝ) ≤ ((κ:ℝ)^4)^M.card := by
  rw [card_powerset,Nat.cast_pow,Nat.cast_ofNat]
  apply le_trans (pow_le_pow_right₀ (by norm_num) (touches_card M))
  rw [pow_mul,pow_mul]
  exact pow_le_pow_left₀ (by positivity)
    (pow_le_pow_left₀ (by positivity) s.twor _) _

def CoversAll (m : Finset (Edge r) → Finset (Edge r)) : Prop :=
  ∀ F, F ⊆ touches (m F)

theorem chosen_covers : CoversAll (chosen (r:=r)) :=
  fun F _ h => mem_touches.mpr ((chosen_cover F).cover _ h)

theorem CoversAll.ne {m : Finset (Edge r) → Finset (Edge r)} (h : CoversAll m)
    {F : Finset (Edge r)} (hf : F ≠ ∅) : m F ≠ ∅ := by
  intro he
  have hp := h F
  rw [he] at hp
  simp [touches,center] at hp
  exact hf hp

theorem CoversAll.fiber {m : Finset (Edge r) → Finset (Edge r)} (h : CoversAll m)
    (D : Finset (Finset (Edge r))) (M : Finset (Edge r)) :
    D.filter (fun F => m F = M) ⊆ (touches M).powerset := by
  intro F hf
  rw [mem_powerset,← (mem_filter.mp hf).2]
  exact h F

end

section
variable {r n κ : ℕ}

theorem CoversAll.fiber_cost {m : Finset (Edge r) → Finset (Edge r)} (h : CoversAll m)
    (s : Scale r n κ) (D : Finset (Finset (Edge r))) (M : Finset (Edge r)) {b c : ℕ}
    (hbc : 4+c ≤ b) :
    (∑ F ∈ D.filter (fun F => m F = M), (tiny κ b)^(m F).card) ≤
      (tiny κ c)^M.card := by
  have ht : ((D.filter fun F => m F = M).card:ℝ) ≤ ((κ:ℝ)^4)^M.card :=
    le_trans (by exact_mod_cast card_le_card (h.fiber D M)) (touches_options s M)
  rw [sum_congr rfl (g:=fun _ => (tiny κ b)^M.card) (fun F hF => by rw [(mem_filter.mp hF).2]),
    sum_const,nsmul_eq_mul]
  apply le_trans (mul_le_mul_of_nonneg_right ht (pow_nonneg (s.tiny_pos _).le _))
  rw [← mul_pow]
  exact pow_le_pow_left₀ (mul_nonneg (by positivity) (s.tiny_pos _).le) (s.spend le_rfl hbc) _

theorem Scale.power_square (s : Scale r n κ) {a b : ℕ} (h : a+3 ≤ b) :
    (1+tiny κ b)^(r*r) ≤ 1+tiny κ a := by
  apply pow_near_one (s.tiny_pos _).le (s.tiny_bounded _) (s.tiny_pos _).le (s.tiny_bounded _)
  rw [Nat.cast_mul]
  apply s.spend (a:=3) _ (by omega)
  rw [show (3:ℕ) = 1+2 by decide,pow_add,pow_one,pow_two]
  exact mul_le_mul s.k2 (mul_le_mul s.rr s.rr (by positivity) s.k0.le)
    (by positivity) s.k0.le

theorem all_subsets_cost (s : Scale r n κ) {a c : ℕ} (h : a+3 ≤ c) :
    (∑ M ∈ (univ : Finset (Finset (Edge r))).erase ∅, (tiny κ c)^M.card) ≤
      tiny κ a := by
  have he : (∑ M : Finset (Edge r), (tiny κ c)^M.card) = (1+tiny κ c)^(r*r) := by
    simpa only [prod_const,powerset_univ,card_univ,Edge,Fintype.card_prod,Fintype.card_fin]
      using (prod_one_add (f:=fun _ => tiny κ c) (univ : Finset (Edge r))).symm
  rw [sum_erase_eq_sub (mem_univ _),he,card_empty,pow_zero]
  linarith [s.power_square h]

theorem CoversAll.sum_cost {m : Finset (Edge r) → Finset (Edge r)} (h : CoversAll m)
    (s : Scale r n κ) (E : Finset (Edge r)) {a b : ℕ} (hab : a+7 ≤ b) :
    (∑ F ∈ E.powerset.erase ∅, (tiny κ b)^(m F).card) ≤ tiny κ a := by
  let D := E.powerset.erase ∅
  have hm (F) (hf : F ∈ D) : m F ∈ (univ : Finset (Finset (Edge r))).erase ∅ :=
    mem_erase.mpr ⟨h.ne (mem_erase.mp hf).1,mem_univ _⟩
  rw [← sum_fiberwise_of_maps_to hm]
  apply le_trans _ (all_subsets_cost s (a:=a) (c:=a+3) le_rfl)
  exact sum_le_sum fun M _ => h.fiber_cost s D M (by omega)

end

section
variable {r n κ : ℕ} {ω : Bits r n} [NeZero n]

structure Regular (ω : Bits r n) (κ : ℕ) : Prop where
  matchAt : UniformMatch ω κ
  coh : Coherent ω κ
  nbr : Neighbor ω κ

namespace Kernel

variable (K : Kernel ω)

theorem score_tail (good : Regular ω κ) (s : Scale r n κ) :
    |score ω K.entry - K.part ∅| ≤ tiny κ 16 * ((1+tiny κ 32)*K.norm) := by
  rw [K.score_expand,← sum_erase_eq_sub (by simp)]
  apply le_trans (abs_sum_le_sum_abs _ _)
  apply le_trans (sum_le_sum fun F hF => K.part_nonempty good.coh good.nbr s good.matchAt F
    (mem_powerset.mp (mem_erase.mp hF).2) (nonempty_iff_ne_empty.mpr (mem_erase.mp hF).1))
  rw [← sum_mul]
  exact mul_le_mul_of_nonneg_right (chosen_covers.sum_cost s _ (by decide))
    (mul_nonneg (add_nonneg zero_le_one (s.tiny_pos _).le) (K.norm_pos good.nbr s).le)

theorem score_close (good : Regular ω κ) (s : Scale r n κ) :
    |score ω K.entry - K.norm| ≤ tiny κ 1 * K.norm := by
  apply le_trans (abs_sub_le (score ω K.entry) (K.part ∅) K.norm)
  apply le_trans (add_le_add (K.score_tail good s) (K.part_empty good.coh good.nbr s))
  rw [← mul_assoc,← add_mul]
  have ht := s.one_add_tiny_mul (a:=16) (b:=32) (c:=1) (by decide) (by decide)
  exact mul_le_mul_of_nonneg_right (by linarith) (K.norm_pos good.nbr s).le

theorem score_lower (good : Regular ω κ) (s : Scale r n κ) :
    (1 - tiny κ 1) * K.norm ≤ score ω K.entry := by
  linarith [(abs_le.mp (K.score_close good s)).1]

theorem score_upper (good : Regular ω κ) (s : Scale r n κ) :
    score ω K.entry ≤ (1 + tiny κ 1) * K.norm := by
  linarith [(abs_le.mp (K.score_close good s)).2]

theorem score_pos (good : Regular ω κ) (s : Scale r n κ) :
    0 < score ω K.entry := by
  apply lt_of_lt_of_le _ (K.score_lower good s)
  apply mul_pos _ (K.norm_pos good.nbr s)
  exact sub_pos.mpr (by rw [tiny,pow_one,div_lt_iff₀ s.k0]; linarith [s.k64])

end Kernel

end

section
variable {r n κ : ℕ}

theorem mark_union_two {A B C : Prop} (h : A → B → C) :
    mark (¬C) ≤ mark (¬A) + mark (¬B) := by
  by_cases ha : A
  · rw [mark_not (not_not.mpr ha),zero_add]
    exact mark_mono (fun hc hb => hc (h ha hb))
  have he : mark (¬ C) ≤ mark (¬ A) := mark_mono fun _ => ha
  exact le_add_of_le_of_nonneg he (mark_nonneg _)

theorem regular_prob [NeZero n] (s : Scale r n κ) :
    (𝔼 ω : Bits r n, mark (¬ Regular ω κ)) ≤ tiny κ 1 := by
  have h (ω : Bits r n) : mark (¬ Regular ω κ) ≤
      mark (¬ UniformMatch ω κ) + (mark (¬ Coherent ω κ) + mark (¬ Neighbor ω κ)) :=
    (mark_union_two (A:=UniformMatch ω κ) (B:=Coherent ω κ ∧ Neighbor ω κ)
      fun ha hb => ⟨ha,hb.1,hb.2⟩).trans
        (add_le_add le_rfl (mark_union_two And.intro))
  apply le_trans (expect_le_expect fun ω _ => h ω)
  rw [expect_add_distrib,expect_add_distrib]
  apply le_trans (add_le_add (uniform_match_prob s) (add_le_add (coherent_prob s) (neighbor_prob s)))
  have ht := s.coeff (a:=16) (b:=1) (show (3:ℝ) ≤ κ by linarith [s.k64]) (by decide)
  linarith

theorem Scale.small (s : Scale r n κ) {a : ℕ} (ha : 0 < a) :
    tiny κ a ≤ 1/64 := by
  apply le_trans (s.tiny_mono ha)
  rw [tiny,pow_one]
  exact one_div_le_one_div_of_le (by norm_num) s.k64

end


end Ramsey.Signed
