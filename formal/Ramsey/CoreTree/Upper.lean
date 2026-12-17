module
public import Ramsey.CoreTree.Finite
public import Ramsey.ReserveJanson.Prefix
public import Ramsey.Window.Solution

/-! # A uniform probability estimate for the shorter search tree -/

@[expose] public section
noncomputable section
open Finset Filter BinaryRamsey
open scoped Classical BigOperators Topology
namespace Ramsey.CoreTree

variable {m : ℕ} {g : RG m}

theorem typical (hw : Window.Uniform (simple g)) (hb : ¬ RamseyBad (Fin (2*m)) g) :
    Typical m (simple g) := by
  intro σ
  refine ⟨(hw σ).1,?_⟩
  intro h hs
  have hp : Local.Pieces h (degree m) := by
    rw [degree,Nat.add_assoc]
    exact ((hw σ).2 h hs).2.1
  apply finite (by omega) (by unfold degree; omega) (by unfold degree; omega) hp
  rintro ⟨x,c,hx,hc⟩
  have he (u v) : edge h u v = edge g (σ u) (σ v) := by
    rw [Bool.eq_iff_iff, ← simple_adj, hs]
    rfl
  exact hb ⟨σ ∘ x,c,σ.injective.comp hx,fun i j hij => (he _ _).symm.trans (hc i j hij)⟩

theorem result : UpperGoal := by
  have hw := Window.solution
  unfold Window.Goal at hw
  filter_upwards [eventually_ge_atTop 2, hw] with m hm h
  rw [← expect_simple] at h ⊢
  have hc := add_le_add h (ReserveJanson.prefix_bound m hm)
  rw [← expect_add_distrib] at hc
  apply le_trans _ (hc.trans_eq (by ring))
  apply expect_le_expect
  intro g _
  by_cases ht : Window.Uniform (simple g) ∧ Window.Both (simple g)
  · by_cases hb : RamseyBad (Fin (2*m)) g
    · unfold flag
      split_ifs <;> norm_num
    · simp [flag,ht,hb,typical ht.1 hb]
  · unfold flag
    split_ifs <;> norm_num

theorem dist_flag {Ω : Type} [Fintype Ω] [Nonempty Ω] (P : Ω → Prop) :
    dist (𝔼 x, flag (P x)) 1 = 𝔼 x, flag (¬ P x) := by
  have h₁ : (𝔼 x, flag (P x)) ≤ 1 := by
    apply expect_le univ_nonempty
    intro x _
    unfold flag
    split <;> norm_num
  have h₂ (x) : flag (¬ P x) = 1 - flag (P x) := by by_cases h : P x <;> simp [flag,h]
  simp only [Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr h₁), neg_sub, h₂,
    expect_sub_distrib, Fintype.expect_const]

theorem success : SuccessGoal := by
  apply Metric.tendsto_nhds.mpr
  intro ε he
  have h := (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2)
    (by norm_num)).eventually_lt_const (show 0 < ε/5 by positivity)
  have hr := result
  unfold UpperGoal at hr
  filter_upwards [h,hr] with m hm hb
  rw [dist_flag]
  exact hb.trans_lt ((lt_div_iff₀' (by norm_num : (0:ℝ) < 5)).mp hm)

end Ramsey.CoreTree
