module
public import Ramsey.CoreRates.Risk
public import Ramsey.CoreRates.Window
public import Ramsey.CoreTailScale.Goal

/-! # All the inequalities for a common set of parameters -/

@[expose] public section
noncomputable section
open scoped Classical BigOperators
open Function Finset Filter
namespace Ramsey.CoreRates

open CoreMix CoreFlow CoreLocal
open CoreDrawScale (tol)
open ReserveJanson (polynomial_decay bucketSize cutoff fullSize largeError localFloor)
open scoped Topology

open Rates
variable {b : Rates} {m : ℕ} {u v c : ℝ}

theorem cost_valid (large : CoreTailScale.Goal) (h : Good b) :
    ∀ᶠ m : ℕ in atTop, (b.budget m).Valid (3*m) := by
  have h0 := h.small.1
  have ht := large b.d b.a b.τ b.ν b.a b.r h.d.1 h.d.2 h.cutoff.1
    (by linarith only [h.cutoff.2,h.sigma.2]) h.small.1 h.small.2
    h.partition.1.le h.partition.2.1 h.small.1 le_rfl
  filter_upwards [ht,short_valid h,CoreDrawScale.tol_eventually,
    (coefficient b).eventually_le_const (by norm_num : (2:ℝ)<3),
    (eta_linear h).eventually_le_const (by norm_num : (1:ℝ)<2),
    start_atoms h,safe_risk h,short_price h] with m h₁ h₂ h₃ h₄ h₅ h₆ h₇ h₈
  have he := Good.etanon b m
  refine ⟨h₂,long_valid h m,?_,⟨he,?_⟩,⟨h.tilt,h₃⟩,⟨?_,(rate_pos _ _).le⟩,h₆,?_,
    ⟨Nat.cast_nonneg _,?_⟩,h0,h₇,h₈,?_⟩
  · exact rate_mono (by linarith only [h.gap.2,h0]) _
  · exact mul_nonneg (by norm_num) (rate_pos _ _).le
  · exact mul_nonneg (by linarith only [h.sigma.2]) (Nat.cast_nonneg _)
  · change (1-4*b.σ)*m + cutoff m b.τ ≤ (1-3*b.σ)*m
    unfold cutoff
    have hτ := h.cutoff.1
    linarith only [Nat.floor_le (show 0 ≤ b.τ*m by positivity),
      mul_le_mul_of_nonneg_right h.cutoff.2 (Nat.cast_nonneg (α:=ℝ) m)]
  · change (1-b.d)*(m:ℝ) ≤ m
    linarith only [mul_nonneg h.d.1.le (Nat.cast_nonneg (α:=ℝ) m)]
  exact h₁ (b.budget m) h₄ h₅ he h₃.1 rfl rfl rfl rfl rfl rfl

theorem front_valid (large : CoreTailScale.Goal) (h : Good b) :
    ∀ᶠ m : ℕ in atTop, (b.front m).Valid (3*m) := by
  filter_upwards [cost_valid large h,h.lists,high h,tilt_room h] with m hb hl hh hr
  exact ⟨hb,hl,hh,hr,headroom h m,le_rfl,
    mul_nonneg (by linarith only [h.d.2]) (Nat.cast_nonneg _),
    floor_price b m,rate_pos _ _⟩

end Ramsey.CoreRates
