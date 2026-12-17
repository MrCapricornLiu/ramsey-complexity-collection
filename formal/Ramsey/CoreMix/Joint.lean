module
public import Ramsey.CoreMix.Price
public import Ramsey.CoreFlow.Draw
public import Ramsey.CoreFlow.Density

/-! # Joining the two posterior scales and the induced error test -/

@[expose] public section
noncomputable section
open scoped Classical BigOperators
open Function Finset Filter
namespace Ramsey.CoreMix

open CoreCost CoreFlow UniformMatrix
open ReserveJanson (Distribution)
open CoreLocal

variable {I V : Type} [Fintype I] [Fintype V]

variable {W B U : Table I V} {p : I → V → ℝ}
  {J P F : I → I → ℝ} {x z : I → V} {w : (I → V) → ℝ} {π : I → ℕ}
  {S : Finset I} {i : I} {m a k C D η Z : ℝ} {s : ℕ}
local notation "n" => Fintype.card I

variable {b : Budget} {t : Test} {R Y : ℝ}

theorem joint_of (ind : InducedGoal) : JointGoal := by
  intro I V _ _ _ _ b W B U p J P F π r
  have d := r.scales
  obtain ⟨hθ,hτ,hτ'⟩ := d.exp
  obtain ⟨x,u,hw,hm,hload⟩ := draw I V W B _ _ _ _ _ _ _ _ r.weights
    d.short.1 d.cuts.1 d.cuts.2 r.cut hθ hτ hτ' d.active.1 d.active.2 d.start
    p π r.inj r.prob r.start
  have hr := retained_mass ind r hw hm
  obtain ⟨hu,_,hd⟩ := data I V W B _ _ r.weights.wt (factor_ge hτ.le)
    (bonus_kernel r.weights) r.weights.power x p u hw
  obtain ⟨w,hw',hs,hd'⟩ := ReserveJanson.normalize hd hu (by norm_num : (0:ℝ)<1/2) hr
  have hy (z : I → V) (hz : w z ≠ 0) := hw.positive r.weights.wt (hs z hz).1
  have he (z : I → V) (hz : w z ≠ 0) := (hs z hz).2
  refine ⟨w,hw',?_,?_,fun _ ht => price_short r hd' he
    (fun z hz => hload z (hs z hz).1) ht,fun _ ht => price_long r hd' he ht⟩
  · exact fun z hz i => (hy z hz).1 i (mem_univ _)
  exact fun z hz i j => (hy z hz).2 i (mem_univ _) j (mem_univ _)

end Ramsey.CoreMix
