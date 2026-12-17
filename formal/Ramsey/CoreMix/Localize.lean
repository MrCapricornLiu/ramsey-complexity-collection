module
public import Ramsey.CoreMix.Position
public import Ramsey.ReserveJanson.LocalGoal

/-! # A deterministic lower bound and localization event -/

@[expose] public section
noncomputable section
open scoped Classical BigOperators
open Function Finset Filter
namespace Ramsey.CoreMix

open CoreCost CoreFlow UniformMatrix CoreLocal CorePartition
open ReserveJanson (Index Token Tuple Forbidden bucketSize bucketRates bucketCost Opposite Covers)
variable {m L M : ℕ} {d a ε : ℝ} {f : Front} {V : Type}
local notation "q" => bucketSize m
local notation "slots" => (3*m)
variable {graph : BitsGraph V}
  {R : Forbidden (3*m) V} {e : Fin (3*m) → Fin (bucketSize m) → V}
  {A : Table (Fin (3*m)) (Fin (bucketSize m))} {c : Bool}
  {p : Fin (3*m) → Fin (bucketSize m) → ℝ}

theorem cost_excludes (r : Regime m q L M f d a) (hg : Typical m L f a graph)
    (ht : AvailablePartition m q M f.b.ν)
    (hr : Opposite (edge graph) c R) (hv : Covers R) (he : Injective (uncurry e)) :
    (1-3*d)*(m:ℝ)^2 < bucketCost R e ∨ d ≤ 0 := by
  by_cases hd : 0 < d
  · left
    obtain ⟨A,hA,h0⟩ := balance r.positive.2.1 r.usable r.valid.budget r.room he (hg.1 c) hr
    have cl : Closed m L M d a f graph R e A := ⟨r,hg,ht,⟨_,hr⟩,hv,he,hA⟩
    have hm : 0 < (m:ℝ) := by exact_mod_cast r.positive.1
    have h₁ := cl.floor r.law uniform_mild
    unfold uniformLaw at h₁
    linarith only [h0,h₁,r.less,mul_pos hd (sq_pos_of_pos hm)]
  exact Or.inr (not_lt.mp hd)

theorem locate (r : Regime m q L M f d a) (hg : Typical m L f a graph)
    (ht : AvailablePartition m q M f.b.ν)
    (hd : 0 < d) (hd' : 5*d ≤ 1/4) (hε : 0 < ε) (hε' : ε ≤ 1)
    {α : ℝ} (hα : α ≤ ε^2/1024) (h₁ : 2*d ≤ α) (h₂ : 9 * Real.sqrt (5*d) + 2*d ≤ α) :
    ReserveJanson.Localized m ε d (edge graph) := by
  intro c R e hr hv he hu
  obtain ⟨M',hm⟩ := repair r.room he (hg.1 c) hr
  have hA := hm.masked r.valid.budget
  have cl : Closed m L M d a f graph R e _ := ⟨r,hg,ht,⟨_,hr⟩,hv,he,hA⟩
  have h₃ := total_bound hm r.valid.budget r.positive.2.1 r.usable
  exact near cl hd hd' (by linarith only [h₃,hu,r.less,mul_nonneg hd.le (sq_nonneg (m:ℝ))])
    (all_rows hm r.valid.budget r.positive.2.1 r.usable) hε hε' hα h₁ h₂

theorem precision (hε : 0 < ε) (hε' : ε ≤ 1) :
    ∃ d α : ℝ, 0 < d ∧ 5*d ≤ 1/4 ∧ α ≤ ε^2/1024 ∧ 2*d ≤ α ∧
      9 * Real.sqrt (5*d) + 2*d ≤ α := by
  let α := ε^2/1024
  have ha : 0 < α := by unfold α; positivity
  have hb : α ≤ 1 := by unfold α; nlinarith
  let d := (α/100)^2 / 5
  have hx : d ≤ α/50000 := by unfold d; nlinarith
  have he : Real.sqrt (5*d) = α/100 := by
    rw [show 5*d = (α/100)^2 by unfold d; ring,Real.sqrt_sq (by positivity)]
  exact ⟨d,α,by unfold d; positivity,by linarith,le_rfl,by linarith,by linarith⟩

end Ramsey.CoreMix
