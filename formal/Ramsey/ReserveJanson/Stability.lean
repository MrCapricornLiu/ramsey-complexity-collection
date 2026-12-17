module
public import Ramsey.ReserveJanson.StableCore
public import Ramsey.ReserveJanson.Balance
public import Ramsey.ReserveJanson.Prefix

/-! # Simultaneous stability for both colours and every relabelling -/

@[expose] public section
noncomputable section
open Finset Filter BinaryRamsey
open scoped Classical BigOperators Topology
namespace Ramsey.ReserveJanson

variable {m : ℕ} {ε a b δ : ℝ}

theorem stable_failure (h : Accuracy m ε a b δ) (g : RG m) :
    1 - flag (Stable m ε δ (simple g)) ≤
      flag (Thin m δ (edge g)) + flag (RamseyBad (Fin (2*m)) g) +
      flag (¬ Localized m a b (edge g)) + flag (¬ Balanced a (edge g)) := by
  have hf (P : Prop) : 0 ≤ flag P := by unfold flag; split <;> norm_num
  by_cases hs : Stable m ε δ (simple g)
  · rw [show flag (Stable m ε δ (simple g)) = 1 by simp [flag,hs], sub_self]
    exact add_nonneg (add_nonneg (add_nonneg (hf _) (hf _)) (hf _)) (hf _)
  have hn : ¬ Conditions m a b δ g := fun d => hs (h.stable d)
  rw [show flag (Stable m ε δ (simple g)) = 0 by simp [flag,hs], sub_zero]
  by_cases hl : Thin m δ (edge g)
  · rw [show flag (Thin m δ (edge g)) = 1 by simp [flag,hl]]
    exact ((le_add_of_nonneg_right (hf _)).trans (le_add_of_nonneg_right (hf _))).trans
      (le_add_of_nonneg_right (hf _))
  by_cases hu : RamseyBad (Fin (2*m)) g
  · rw [show flag (RamseyBad (Fin (2*m)) g) = 1 by simp [flag,hu]]
    exact ((le_add_of_nonneg_left (hf _)).trans (le_add_of_nonneg_right (hf _))).trans
      (le_add_of_nonneg_right (hf _))
  by_cases hz : Localized m a b (edge g)
  · have hb : ¬ Balanced a (edge g) := fun hb => hn ⟨hl,hu,hz,hb⟩
    simp [flag,hl,hu,hz,hb]
  simp only [flag,ite_eq_right hl,ite_eq_right hu,ite_eq_left hz,zero_add]
  exact le_add_of_nonneg_right (hf _)

theorem stable_error (h : Accuracy m ε a b δ) (hm : 2 ≤ m) :
    dist (𝔼 G : SimpleGraph (Vertex m), flag (Stable m ε δ G)) 1 ≤
      (𝔼 g : RG m, flag (Thin m δ (edge g))) + 2 * (1/2 : ℝ)^m +
      (𝔼 g : RG m, flag (¬ Localized m a b (edge g))) +
      (𝔼 g : RG m, flag (¬ Balanced a (edge g))) := by
  rw [← expect_simple]
  have ht : (𝔼 g : RG m, flag (Stable m ε δ (simple g))) ≤ 1 := by
    apply expect_le univ_nonempty
    intro g _
    unfold flag
    split <;> norm_num
  rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr ht), neg_sub]
  have hh := expect_le_expect (s := univ) (fun g _ => stable_failure h g)
  simp only [expect_sub_distrib, Fintype.expect_const, expect_add_distrib] at hh
  exact hh.trans (add_le_add (add_le_add (add_le_add le_rfl (prefix_bound m hm)) le_rfl) le_rfl)

theorem stability (h : ThinGoal) (loc : LocalGoal) : StabilityGoal := by
  intro ε he
  let a := min (ε/30) (1/4)
  have ha : 0 < a := lt_min (by positivity) (by norm_num)
  have ha' : a ≤ 1/4 := min_le_right _ _
  have hl : 30 * a ≤ ε := (le_div_iff₀' (by norm_num : (0:ℝ) < 30)).mp (min_le_left _ _)
  obtain ⟨b,hb,hloc⟩ := loc a ha (by linarith only [ha'])
  let δ := min a (b/6)
  have hd : 0 < δ := lt_min ha (by positivity)
  have hs : δ ≤ a := min_le_left _ _
  have hd' : δ < 1/2 := by linarith only [hs,ha']
  have hi : 6 * δ ≤ b := (le_div_iff₀' (by norm_num : (0:ℝ) < 6)).mp (min_le_right _ _)
  refine ⟨δ,hd,Metric.tendsto_nhds.mpr ?_⟩
  intro η hη
  have hη' : 0 < η / 4 := by positivity
  have hr := (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1/2)
    (by norm_num)).eventually_lt_const (show 0 < η / 8 by positivity)
  filter_upwards [accuracy hd hs ha' hl hi, eventually_ge_atTop 2, hr,
    h δ hd hd' (η/4) hη', hloc (η/4) hη', balance a ha (η/4) hη'] with m hm h₂ hr' ht hu hv
  apply lt_of_le_of_lt (stable_error hm h₂)
  linarith only [hr',ht,hu,hv]

end Ramsey.ReserveJanson
