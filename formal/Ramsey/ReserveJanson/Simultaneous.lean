module
public import Ramsey.ReserveJanson.Book
public import Ramsey.ReserveJanson.Fades

/-! # All eligible fixed records have a hit with probability tending to one -/

@[expose] public section
noncomputable section
open Filter
open scoped Classical BigOperators
namespace Ramsey.ReserveJanson

theorem simultaneous : SimultaneousGoal := by
  intro C d lam τ γ ζ q L hC ht hl hg hz hz' hq ε he
  filter_upwards [hq, growth C d lam τ γ ζ hC ht hl hg hz,
    (fades ζ q L hz hz' hq).eventually_le_const he] with m hm hs hε
  intro D left right hc J Ω B _ _ _ _ _ X _ F key v read
  obtain ⟨_, _, _, hr, hb⟩ := hs
  exact (book m (3 * m) (q m) (L m) D left right hm.1 hc J Ω B X F key v read
    (cutoff m τ) (fullSize m C d) (factor m lam τ) (largeError m γ) (tolerance m ζ)
    (by unfold tolerance; positivity) hr hb).trans hε

end Ramsey.ReserveJanson
