module
public import Ramsey.TreeProfile.Upper
public import Ramsey.Palette.MaximumSolution

/-! # Attained extrema and the full support range -/

@[expose] public section
noncomputable section
open Function Finset Filter BinaryRamsey
open Ramsey.Palette Ramsey.Palette.Maximum
open scoped Classical BigOperators

namespace Ramsey.TreeProfile

variable {m L : ℕ} {ε ε' C C' : ℝ}

theorem exponent_nonneg (hm : 1 ≤ m) : 0 ≤ exponent m L := by
  have hm' : (1:ℝ) ≤ m := by exact_mod_cast hm
  unfold exponent
  split_ifs with hl
  · have h := Real.logb_nonneg (by norm_num : (1:ℝ) < 2) hm'
    unfold smallScale
    positivity
  · have hl' : (1:ℝ) ≤ L := by exact_mod_cast (show 1 ≤ L by omega)
    exact mul_nonneg (Nat.cast_nonneg _) (Real.logb_nonneg (by norm_num) hl')

theorem Profile.relax (hm : 1 ≤ m) (h : Profile m L ε C)
    (he : ε' ≤ ε) (hc : C ≤ C') : Profile m L ε' C' := by
  obtain ⟨hne,⟨p,hi,hs,hlo⟩,n,hn,hmin,hmax⟩ := h
  have hl := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 2)
    (mul_le_mul_of_nonneg_right he (exponent_nonneg (L := L) hm))
  have hu := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 2)
    (mul_le_mul_of_nonneg_right hc (exponent_nonneg (L := L) hm))
  exact ⟨hne,⟨p,hi,hs,fun k hk => hl.trans (hlo k hk)⟩,n,hn,hl.trans hmin,hmax.trans hu⟩

theorem small_profile (up : UpperGoal) (hm : 64 ≤ m) (hl : L ≤ 2*(2^partBits m)^2) :
    Profile m L (1/32) 2048 := by
  obtain ⟨p,hi,hp,hlo⟩ := small_lower (by omega : 16 ≤ m) L
  let allowed := univ.filter fun u : Names m => u.support.card ≤ L
  let best (u : Names m) := sInf (costs u)
  have mem (u : Names m) : u ∈ allowed ↔ u.support.card ≤ L := by simp [allowed]
  have ht (u : Names m) (hu : u.support.card ≤ L) : (costs u).Nonempty := by
    obtain ⟨n,hn,_⟩ := small_upper up hm hl u hu
    exact ⟨n,hn⟩
  have least (u : Names m) (hu : u.support.card ≤ L) : IsLeast (costs u) (best u) :=
    ⟨Nat.sInf_mem (ht u hu),fun _ hn => Nat.sInf_le hn⟩
  have hpm := (mem p).mpr hp
  obtain ⟨u,hu,hmax⟩ := exists_max_image allowed best ⟨_,hpm⟩
  have hus := (mem u).mp hu
  unfold Profile exponent
  rw [ite_eq_left hl]
  refine ⟨ht,⟨p,hi,hp,hlo⟩,best u,⟨⟨u,hus,least u hus⟩,?_⟩,?_,?_⟩
  · rintro n ⟨v,hv,hn⟩
    exact (hn.2 (least v hv).1).trans (hmax v ((mem v).mpr hv))
  · exact (hlo _ (least p hp).1).trans (Nat.cast_le.mpr (hmax p hpm))
  · obtain ⟨n,hn,hu'⟩ := small_upper up hm hl u hus
    exact (Nat.cast_le.mpr ((least u hus).2 hn)).trans hu'

theorem large_profile (hl : 2*(2^partBits m)^2 < L)
    (h : Maximum.Profile 1 2 m L ε) : Profile m L ε 64 := by
  obtain ⟨hi,hs,_,⟨hne,hlo,hmax⟩,_⟩ := h
  unfold Profile exponent
  rw [ite_eq_right (not_le_of_gt hl)]
  exact ⟨hne,⟨_,hi,hs,hlo⟩,hmax⟩

theorem finish (up : UpperGoal) : Goal := by
  obtain ⟨ε,he,hlarge⟩ := Maximum.tradeoff 1 2 le_rfl le_rfl
  refine ⟨min ε (1/32),2048,lt_min he (by norm_num),by norm_num,?_⟩
  filter_upwards [eventually_ge_atTop (64 : ℕ),hlarge] with m hm hbig
  intro L hL
  rcases le_or_gt L (2*(2^partBits m)^2) with hl | hl
  · exact (small_profile up hm hl).relax (by omega) (min_le_right _ _) le_rfl
  · exact (large_profile hl (hbig L hl.le hL)).relax (by omega)
      (min_le_left _ _) (by norm_num)

end Ramsey.TreeProfile
