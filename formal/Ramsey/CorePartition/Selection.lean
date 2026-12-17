module
public import Ramsey.CorePartition.RestFour

/-! # A single draw simultaneously passes all three tests -/

@[expose] public section
noncomputable section
open scoped Classical BigOperators
open Finset
namespace Ramsey.CorePartition

open CoreCost CoreLocal

theorem selection : SelectionGoal := by
  intro I V G _ _ _ _ p A B g R D δ ω ν hp ha hd hu hs h₀ h₁ hg hc hb he hf hν hν' ht
  have h : LawData D g R ω := ⟨hd,hu,⟨hs,h₀,h₁⟩,hg,hc⟩
  let f (z : Toss G) := c4 (reserved g (drawn z) - plan D)
  let t (z : Toss G) := c4 (price D (reserved g (drawn z)) - plan D)
  let u (z : Toss G) := mixedC4 p (rest A D (reserved g (drawn z)))
  have hmean : independent (coin R) (fun z => f z + t z + u z) ≤ δ + 36*ω := by
    have hres : independent (coin R) u ≤ mixedC4 p B + 12*ω := rest_four hp ha h hb he
    have hf' : independent (coin R) f ≤ 12*ω := reserve_four h
    have ht' : independent (coin R) t ≤ 12*ω := price_four h
    rw [independent_add,independent_add]
    linarith only [hf',ht',hres,hf]
  obtain ⟨z,hz⟩ := pick (coin_law h.table) hmean
  have hk := reserved_kernel g z
  have hF : 0 ≤ f z := c4_nonneg (reserve_symm hd hk)
  have hT : 0 ≤ t z := c4_nonneg (price_symm hd hk)
  have hU : 0 ≤ u z := mixedC4_nonneg hp (rest_symm ha hd hk)
  refine ⟨drawn z,drawn_diag z,drawn_symm z,?_,?_,?_⟩
  · intro S
    by_contra! hbad
    have ht' : 16 * ν^4 ≤ f z := c4_of_mass (reserve_symm hd hk) hν hbad
    linarith only [hz,hT,hU,ht,ht']
  · intro S
    by_contra! hbad
    have ht' : 16 * ν^4 ≤ t z := c4_of_mass (price_symm hd hk) hν hbad
    linarith only [hz,hF,hU,ht,ht']
  change u z ≤ ν
  linarith only [hz,hF,hT,hν']

end Ramsey.CorePartition
