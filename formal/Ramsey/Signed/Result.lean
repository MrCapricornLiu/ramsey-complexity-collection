module
public import Ramsey.Signed.Character

/-! # Lower bounds for vector-valued tests on random cross tables -/

@[expose] public section
noncomputable section
open Finset Filter Function
open scoped Classical BigOperators
open Ramsey.Guards (mark mark_of mark_not mark_nonneg mark_and mark_mono mark_union
  mark_all mark_sum avg_product avg_update)
namespace Ramsey.Signed

section
variable {r n d κ : ℕ} {ω : Bits r n}

theorem ratio_bound {δ A B : ℝ} (hd : 0 ≤ δ) (he : δ ≤ 1/64) (hb : 0 ≤ B)
    (h : (1-δ)*A ≤ (1+δ)*B) : A ≤ (1+4*δ)*B := by
  have hc : 1+δ ≤ (1-δ)*(1+4*δ) := by nlinarith
  apply le_of_mul_le_mul_left _ (show 0 < 1-δ by linarith)
  rw [← mul_assoc]
  exact h.trans (mul_le_mul_of_nonneg_right hc hb)

theorem Regular.power [NeZero n] (good : Regular ω κ) (s : Scale r n κ)
    {T : Tables r n d} (ht : Tests (graph ω) d T) :
    (4/3:ℝ)^(r*r) ≤ (1 + 4*tiny κ 1) * 2^d := by
  have h := ((neutral ω).score_lower good s).trans ((neutral_le good s ht).trans
    (mul_le_mul_of_nonneg_left ((full ω).score_upper good s) (by positivity)))
  rw [neutral_norm,← mul_assoc,mul_left_comm ((2:ℝ)^d),← mul_assoc (1+_)] at h
  exact ratio_bound (s.tiny_pos _).le (s.small (by decide)) (by positivity)
    (le_of_mul_le_mul_right h ((full ω).norm_pos good.nbr s))

theorem Regular.hard [NeZero n] (good : Regular ω κ) (s : Scale r n κ) : Hard (graph ω) := by
  intro d T ht
  by_contra! h
  have h₀ : 1+4*tiny κ 1 < 4/3 := by
    linarith [s.small (a:=1) (by decide)]
  have h₁ : (2:ℝ) ≤ (4/3:ℝ)^4 := by norm_num
  have hn : (1+4*tiny κ 1)*2^d < (4/3:ℝ)^(r*r) := calc
    _ < (4/3:ℝ) * 2^d := mul_lt_mul_of_pos_right h₀ (by positivity)
    _ ≤ (4/3:ℝ) * ((4/3:ℝ)^4)^d :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by norm_num) h₁ _) (by norm_num)
    _ = (4/3:ℝ)^(4*d+1) := by rw [← pow_mul,pow_succ']
    _ ≤ _ := pow_le_pow_right₀ (by norm_num) h
  exact hn.not_ge (good.power s ht)

theorem Regular.sharp [NeZero n] (good : Regular ω κ) (s : Scale r n κ)
    {ε : ℝ} (he : 4*tiny κ 1 ≤ ε * Real.log 2) : Sharp (graph ω) ε := by
  intro d T ht
  have hp := s.tiny_pos 1
  have h := Real.log_le_log (by positivity) (good.power s ht)
  rw [Real.log_pow,Real.log_mul (by positivity) (by positivity),Real.log_pow,Nat.cast_mul] at h
  rw [← mul_div_assoc,div_le_iff₀ (Real.log_pos (by norm_num))]
  linarith [Real.log_le_sub_one_of_pos (show 0 < 1+4*tiny κ 1 by positivity)]

end

section
theorem tests_at {a r : ℕ} (ha : 24576 ≤ a) (hr : 1 ≤ r) (hn : r ≤ a/4096) :
    (𝔼 ω : Bits r (2^a), mark (¬ Hard (graph ω))) < 1/4 := by
  have hk : 64 ≤ unitScale (2^a) := by
    rw [unitScale,Nat.log_pow (by decide)]
    exact Nat.pow_le_pow_right (n:=2) (show 0 < 2 by decide)
      (show 6 ≤ a/4096 by omega)
  have s := scale_of hk hr (Nat.pow_le_pow_right (by decide) (by omega))
  have h (ω : Bits r (2^a)) : mark (¬ Hard (graph ω)) ≤ mark (¬ Regular ω (unitScale (2^a))) :=
    mark_mono fun hnot hreg => hnot (hreg.hard s)
  apply lt_of_le_of_lt ((expect_le_expect fun ω _ => h ω).trans (regular_prob s))
  exact lt_of_le_of_lt (s.small (by decide)) (by norm_num)

theorem tests : TestsGoal := by
  filter_upwards [eventually_ge_atTop 24576] with a ha
  exact fun _ hr hn => tests_at ha hr hn

theorem eventually_tiny {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, tiny (unitScale n) 1 < ε := by
  have ht : Tendsto unitScale atTop atTop := tendsto_atTop.mpr eventually_scale
  have h := (tendsto_one_div_atTop_nhds_zero_nat.comp ht).eventually (gt_mem_nhds he)
  simpa only [tiny,pow_one,Function.comp_def] using h

theorem sharp : SharpGoal := by
  intro ε he
  have hlog : 0 < ε*Real.log 2/4 := by
    have := Real.log_pos (show (1:ℝ) < 2 by norm_num)
    positivity
  filter_upwards [eventually_scale 64,eventually_tiny he,eventually_tiny hlog] with n hn hε hδ
  intro r hr hsize
  have s := scale_of hn hr hsize
  have : NeZero n := ⟨s.npos.ne'⟩
  have h (ω : Bits r n) : mark (¬ Sharp (graph ω) ε) ≤ mark (¬ Regular ω (unitScale n)) :=
    mark_mono fun hnot hreg => hnot (hreg.sharp s (by linarith))
  exact lt_of_le_of_lt ((expect_le_expect fun ω _ => h ω).trans (regular_prob s)) hε

end


end Ramsey.Signed
