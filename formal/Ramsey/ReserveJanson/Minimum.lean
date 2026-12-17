module
public import Ramsey.ReserveJanson.Optimum
public import Ramsey.ReserveJanson.Prefix

/-! # The minimum ratio follows from the single-selector bound -/

@[expose] public section
noncomputable section
open Finset Filter BinaryRamsey
open scoped Classical BigOperators Topology
namespace Ramsey.ReserveJanson

theorem optimum_error {m : ℕ} {ε a : ℝ} (hm : 2 ≤ m) (ha : 0 < a) (he : a ≤ ε) :
    dist (𝔼 G : SimpleGraph (Vertex m), flag (Optimum m ε G)) 1 ≤
      (𝔼 g : RG m, flag (Thin m a (edge g))) + 2 * (1/2 : ℝ)^m := by
  rw [← expect_simple]
  have ht : (𝔼 g : RG m, flag (Optimum m ε (simple g))) ≤ 1 := by
    apply expect_le univ_nonempty
    intro g _
    unfold flag
    split <;> norm_num
  rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr ht), neg_sub]
  apply le_trans _ (add_le_add (le_refl _) (prefix_bound m hm))
  have h (g : RG m) : 1 - flag (Optimum m ε (simple g)) ≤
      flag (Thin m a (edge g)) + flag (RamseyBad (Fin (2*m)) g) := by
    have hf (P : Prop) : 0 ≤ flag P := by unfold flag; split <;> norm_num
    by_cases hb : Thin m a (edge g)
    · rw [show flag (Thin m a (edge g)) = 1 by simp [flag,hb]]
      exact (sub_le_self _ (hf _)).trans (le_add_of_nonneg_right (hf _))
    by_cases hc : RamseyBad (Fin (2*m)) g
    · rw [show flag (RamseyBad (Fin (2*m)) g) = 1 by simp [flag,hc]]
      exact (sub_le_self _ (hf _)).trans (le_add_of_nonneg_left (hf _))
    obtain ⟨u, hu, hs⟩ := optimum (by omega) ha hb hc
    have ho : Optimum m ε (simple g) := ⟨u,hu.trans he,hs⟩
    simp [flag,ho,hb,hc]
  simpa only [expect_sub_distrib, Fintype.expect_const, expect_add_distrib] using
    (expect_le_expect (s := univ) (fun g _ => h g))

theorem minimum (h : ThinGoal) : MinimumGoal := by
  intro ε he
  let a := min ε (1/4)
  have ha : 0 < a := lt_min he (by norm_num)
  have ha' : a < 1/2 := lt_of_le_of_lt (min_le_right _ _) (by norm_num)
  apply Metric.tendsto_nhds.mpr
  intro δ hd
  have hd' : 0 < δ / 2 := by positivity
  have hr := (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1/2)
    (by norm_num)).eventually_lt_const (show 0 < δ / 4 by positivity)
  filter_upwards [eventually_ge_atTop 2, h a ha ha' (δ / 2) hd', hr] with m hm ht hr'
  apply lt_of_le_of_lt (optimum_error hm ha (min_le_left _ _))
  linarith only [ht, hr']

end Ramsey.ReserveJanson
