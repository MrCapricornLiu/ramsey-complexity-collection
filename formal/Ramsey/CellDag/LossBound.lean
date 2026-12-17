module
public import Ramsey.CellDag.Aggregate

/-! # A failed density test forces a large deficit at the old order -/

@[expose] public section
noncomputable section
open scoped Classical BigOperators
open Function Finset Filter
namespace Ramsey.CellDag

open CellRank CellTree

variable {m s : ℕ}

theorem volume_pos (m d : ℕ) : 0 < volume m d := by
  refine sum_pos' (fun _ _ => Nat.zero_le _) ⟨0,by simp,?_⟩
  simp

theorem density_failure (r : RankGoal) (q : RatioGoal) (hv : Volumes m)
    {t : ℕ} (ht : t ≤ 81) (hs : t*2^s ≤ 100*volume s (half m))
    (T : Finset (Vert m)) (hb : ¬Density (half m) t 100 T) :
    2^s ≤ 10 * gap (high m) T := by
  unfold Density at hb
  push Not at hb
  obtain ⟨U,hu,h⟩ := hb
  have hc : 2^s < U.card := by
    by_contra! hcard
    have h₁ := Nat.mul_le_mul_right U.card hs
    have h₂ := Nat.mul_le_mul_left 100 (r m (half m) s U hcard)
    apply (Nat.not_le.mpr h)
    apply Nat.le_of_mul_le_mul_left _ (show 0 < 2^s by positivity)
    calc
      _ = t*2^s*U.card := by ring
      _ ≤ _ := h₁
      _ = 100*(volume s (half m)*U.card) := by ring
      _ ≤ _ := h₂
      _ = _ := by ring
  have hed : half m ≤ high m := by unfold half degree high rows; omega
  have hr : 91*rk (high m) U ≤ 100*rk (half m) U := by
    apply Nat.le_of_mul_le_mul_left _ (volume_pos m (high m))
    calc
      _ = (91 * volume m (high m)) * rk (high m) U := by ring
      _ ≤ (100 * volume m (half m)) * rk (high m) U :=
        Nat.mul_le_mul_right _ hv.ratio
      _ = 100 * (volume m (half m) * rk (high m) U) := by ring
      _ ≤ 100 * (volume m (high m) * rk (half m) U) :=
        Nat.mul_le_mul_left 100 (q m (half m) (high m) U hed)
      _ = _ := by ring
  have hk := Nat.mul_le_mul_right U.card ht
  apply le_trans _ (Nat.mul_le_mul_left 10 (gap_mono (d:=high m) hu))
  unfold gap
  omega

theorem loss_lower (r : RankGoal) (q : RatioGoal) (hv : Volumes m)
    {t : ℕ} (ht : t ≤ 81) (hs : t*2^s ≤ 100*volume s (half m)) (g : RG m) (c : Bool)
    (T : Finset (Vert m)) (hT : T ⊆ exceptions g c t) :
    (T.card:ℝ) * (2:ℝ)^s/10 ≤ damage T c (Function.uncurry g) := by
  rw [mul_div_assoc,← nsmul_eq_mul,← sum_const]
  apply sum_le_sum
  intro u hu
  have he := density_failure r q hv ht hs _ (mem_filter.mp (hT hu)).2
  have hsub : neighbours g c u ⊆ picked (readEdge g ∘ fun v => (u,v)) c := by
    intro v hv
    rcases (mem_filter.mp hv).2 with ⟨hn,he⟩
    exact mem_filter.mpr ⟨mem_univ _,(ite_eq_right hn).trans he⟩
  rw [div_le_iff₀ (by norm_num),mul_comm,loss]
  change _ ≤ 10 * (gap (high m) (picked (readEdge g ∘ fun v => (u,v)) c) : ℝ)
  exact_mod_cast he.trans (Nat.mul_le_mul_left 10 (gap_mono hsub))

end Ramsey.CellDag
