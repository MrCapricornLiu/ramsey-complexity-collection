module
public import Ramsey.CoreRates.Rates
public import Ramsey.CoreCountScale.Goal
public import Ramsey.CoreDrawScale.Result

/-! # Order of the choices of all constants -/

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

theorem choose_constants (count : CoreCountScale.CountGoal)
    (d : ℝ) (hd : 0 < d) (hd' : d ≤ 1/4) : ∃ b : Rates, Good b ∧ b.d = d := by
  let σ := d/16
  have hσ : 0 < σ := by unfold σ; positivity
  have he : σ ≤ 1/8 := by unfold σ; linarith
  obtain ⟨τ,ht,ht',hlist⟩ := count σ hσ he
  let a := d*τ/200
  have ha : 0 < a := by unfold a; positivity
  let χ := min (σ/4) (a^4/16)
  have hx : 0 < χ := by unfold χ; positivity
  have hx' : χ ≤ σ/4 := min_le_left _ _
  let ξ := min (a/2) (σ^2*χ^2/2000)
  have hv : 0 < ξ := by unfold ξ; positivity
  have hv' : ξ ≤ σ^2*χ^2/2000 := min_le_right _ _
  have hc : ξ^4+8*χ ≤ a^4 := by
    have h0 : ξ^4 ≤ (a/2)^4 := pow_le_pow_left₀ hv.le (min_le_left _ _) _
    linarith only [h0,show χ ≤ a^4/16 from min_le_right _ _,pow_nonneg ha.le 4]
  let ν := min a (min ξ (ξ^4/4))
  have hn : 0 < ν := by unfold ν; positivity
  have hn' : ν ≤ min ξ (ξ^4/4) := min_le_right _ _
  obtain ⟨r,hr⟩ := exists_nat_ge (4/a)
  have hr' : 4 ≤ a * ((r:ℝ)+1) := by
    linarith only [(div_le_iff₀ ha).mp hr,ha]
  obtain ⟨θ,hθ,hdec⟩ := CoreDrawScale.result (1-4*σ) (1-8*σ) (a/32)
    (by linarith) (by linarith) (by positivity)
  refine ⟨⟨d,σ,τ,a,χ,ξ,ν,r,θ⟩,?_,rfl⟩
  exact ⟨⟨hd,hd'⟩,show 16*σ = d by unfold σ; ring,⟨ht,ht'⟩,⟨ha,le_rfl⟩,
    ⟨hx,hx',hc⟩,⟨hv,show 2000*ξ ≤ σ^2*χ^2 by linarith only [hv']⟩,
    ⟨hn,min_le_left _ _,hn'.trans (min_le_left _ _),
      show 4*ν ≤ ξ^4 by linarith only [hn'.trans (min_le_right _ _)]⟩,
    hr',hθ,hdec,hlist⟩

end Ramsey.CoreRates
