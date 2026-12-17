module
public import Ramsey.CoreMix.Tests
public import Ramsey.CoreMix.Scale

/-! # Keeping all the good events on one law -/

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

def off (b : Budget) (B : Table I V) (J : I → I → ℝ) (z : I → V) :=
  ∃ S, b.δ*(n:ℝ)^2 < |mass (sample B z) S - mass J S|

def passed (b : Budget) (W B : Table I V) (p : I → V → ℝ)
    (J : I → I → ℝ) (π : I → ℕ) (z : I → V) :=
  ¬ spill b.short W p b.η (shortList π b.s) z ∧
  ¬ spill b.all W p b.η (longList I) z ∧ ¬ off b B J z

theorem keep_events (hw : ∀ z, 0 ≤ w z)
    (f g h : (I → V) → Prop) :
    (∑ z, w z) ≤ event w (fun z => ¬ f z ∧ ¬ g z ∧ ¬ h z) +
      event w f + event w g + event w h := by
  unfold event
  simp only [← sum_add_distrib]
  apply sum_le_sum
  intro z _
  have := hw z
  by_cases hf : f z <;> by_cases hg : g z <;> by_cases hh : h z <;>
    simp only [flag,hf,hg,hh] <;> norm_num <;> linarith

theorem retained_mass [Nonempty I] (ind : InducedGoal)
    (r : Ready b W B U p J P F π)
    (hw : Flow W b.short.atom (factor b.τ) univ x p w)
    (hm : 1 - b.waste n ≤ ∑ z, w z) :
    1/2 ≤ event w (passed b W B p J π) := by
  have d := r.scales
  obtain ⟨ha,hd⟩ := d.cuts
  have h₁ := estimate r.weights d.short ha hd r.cut hw r.prob le_rfl
    _ (short_valid π b.s) (short_height π r.list)
  have h₂ := estimate r.weights d.long ha hd r.wider hw r.prob d.ordered
    (longList I) (fun _ h => (mem_filter.mp h).2) (long_height I)
  have h₃ := ind r.weights.wt r.marks d.short.1 (factor_ge d.exp.2.1.le)
    ha hd r.cut hw hm r.four b.δ d.delta
  have h₄ := keep_events hw.nonneg (spill b.short W p b.η (shortList π b.s))
    (spill b.all W p b.η (longList I)) (off b B J)
  have h₅ := d.risk
  unfold Budget.risk Budget.init at h₅
  unfold passed
  unfold off at h₄ ⊢
  linarith only [hm,h₁,h₂,h₃,h₄,h₅]

theorem Passed.short (h : passed b W B p J π z) (hs : S.card ≤ b.s) (hi : i ∈ Sᶜ) :
    Normal p W b.short.cutoff (b.short.limit n b.η) z (preceding S Sᶜ π i) i :=
  Classical.byContradiction fun hn => h.1 ⟨_,short_contains π hs hi,hn⟩

theorem Passed.long (h : passed b W B p J π z) (hi : i ∉ S) :
    Normal p W b.all.cutoff (b.all.limit n b.η) z S i :=
  Classical.byContradiction fun hn => h.2.1 ⟨(i,S),mem_filter.mpr ⟨mem_univ _,hi⟩,hn⟩

theorem Passed.uniform (h : passed b W B p J π z)
    (hh : ∀ T, |mass J T - mass P T| ≤ b.ν * (n:ℝ)^2) (T : Finset I) :
    |mass (sample B z) T - mass P T| ≤ b.error n := by
  have h0 : |mass (sample B z) T - mass J T| ≤ b.δ * (n:ℝ)^2 :=
    le_of_not_gt fun hn => h.2.2 ⟨T,hn⟩
  apply le_trans (abs_sub_le _ (mass J T) _)
  unfold Budget.error
  linarith only [h0,hh T]

end Ramsey.CoreMix
