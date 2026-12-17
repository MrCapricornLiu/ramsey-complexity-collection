module
public import Ramsey.CoreRates.Valid
public import Ramsey.CoreRates.Choose
public import Ramsey.CoreSpaceScale.Goal

/-! # An eventual numerical regime for every group bound -/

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

theorem make_spec (large : CoreTailScale.Goal) (space : CoreSpaceScale.Goal)
    (h : Good b) : Nonempty (Specs b.d) := by
  have hd := h.d.1
  have ht := h.cutoff.1
  have hν := h.partition.1
  have ha := h.small.1
  refine ⟨⟨b.a,b.ν,b.τ,b.d*b.τ/2,
    ⟨ha,hν,ht,by linarith only [h.sigma.2,h.gap.2,h.cutoff.2],by positivity⟩,?_⟩⟩
  intro M
  obtain ⟨ζ,L,hζ,hζ',hw⟩ := space b.a b.σ ha h.above h.sigma.1 h.sigma.2 M
  refine ⟨ζ,L,b.front,hζ,hζ',?_⟩
  have hi := (init_limit h).eventually_le_const (show 0 < b.d/9 by positivity)
  filter_upwards [front_valid large h,ReserveJanson.bucket_size,hw,hi,repair_room h,
    eventually_gt_atTop M] with m hv hq hL hm hr ht'
  obtain ⟨h₀,h₁,h₂,h₃,h₄⟩ := hL
  have hh : 1 ≤ localFloor m b.a :=
    rate_ge (show 0 ≤ 1-2*b.a by linarith only [h.above]) m
  have he : 9*b.ν ≤ b.d := by
    linarith only [h.gap.2,h.margin,h.partition.2.1,ha]
  exact ⟨h₀,⟨⟨by omega,hq.1,h₁⟩,by omega,hv,h₂,hr,
    show 9*(b.budget m).init ≤ b.d by linarith only [hm],he,rfl,h₃,h₄,hh⟩,
    rfl,rfl,rfl,rfl,rfl⟩

theorem feasible (count : CoreCountScale.CountGoal)
    (large : CoreTailScale.Goal) (space : CoreSpaceScale.Goal) : ScaleGoal := by
  intro d hd hd'
  obtain ⟨b,h,rfl⟩ := choose_constants count d hd hd'
  exact make_spec large space h

end Ramsey.CoreRates
