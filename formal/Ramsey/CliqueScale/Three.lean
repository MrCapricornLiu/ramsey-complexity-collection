module
public import Ramsey.CliqueScale.Join

/-! # Two and three consecutive lifts -/

@[expose] public section
noncomputable section
open scoped Classical BigOperators
open Function Finset Filter
namespace Ramsey.CliqueScale

open Real CliqueLift

variable {k x q p B r i : ℕ}

def constant : ℝ := 1 / (2^19 * (exp 12001)^3)
lemma constant_pos : 0 < constant := by unfold constant; positivity

lemma Large.win (v : Large k x) (h : Sized k x q p B r i) (hr : r ≤ 19) (hi : i ≤ 3) :
    Wins k q r constant := by
  obtain ⟨N,hN,hl⟩ := h
  refine ⟨N,?_,hN.unlabelled⟩
  have hp : 0 ≤ scale k := by
    have h := v.logs
    unfold scale
    positivity
  apply le_trans _ hl
  apply pow_le_pow_left₀ (mul_nonneg constant_pos.le (pow_nonneg hp _))
  have he : 1 ≤ exp 12001 := Real.one_le_exp_iff.mpr (by norm_num)
  calc
    _ = scale k^r / (2^19 * exp 12001^3) := by unfold constant; ring
    _ ≤ scale k^r / (2^r * exp 12001^i) := by gcongr; norm_num
    _ = (scale k/2)^r / exp 12001^i := by rw [div_pow]; ring
    _ ≤ _ := div_le_div_of_nonneg_right
      (pow_le_pow_left₀ (by positivity) v.approx _) (by positivity)

lemma unit_bill {u a : ℕ} (hx : 1 ≤ x) (hu : a+2*(a+u) = 27) :
    x^a * (x^a*(x^u+1))^2 ≤ 4*x^27 := by
  calc
    _ ≤ x^a * (x^a*(x^u*2))^2 := by
      have hle : 1 ≤ x^u := one_le_pow₀ hx
      gcongr
      omega
    _ = 4*x^(a+2*(a+u)) := by rw [pow_add,mul_comm 2, pow_mul,pow_add]; ring
    _ = _ := by rw [hu]

theorem Large.three (v : Large k x) (inputs : Ingredients) :
    Wins k 3 12 constant ∧ Wins k 5 19 constant := by
  have hx : 1 ≤ x := le_trans (by decide) v.enough
  have ha : Sized k x 2 1 (x^9+1) 9 1 :=
    v.step inputs (start v.large) (by decide) (by decide) 9 (by decide)
      (by ring_nf; omega)
  have hb : Sized k x 3 2 (x^3+1) 12 2 :=
    v.step inputs ha (by decide) (by omega) 3 (by decide) (unit_bill hx (by decide))
  have hc : Sized k x 5 3 (x^7+1) 19 3 :=
    v.step inputs hb (by decide) (by omega) 7 (by decide) (unit_bill hx (by decide))
  exact ⟨v.win hb (by decide) (by decide),v.win hc (by decide) (by decide)⟩

theorem combine (inputs : Ingredients) : Goal := by
  refine ⟨constant,constant_pos,?_⟩
  filter_upwards [eventual] with k hk
  obtain ⟨x,hx⟩ := hk
  exact hx.three inputs

end Ramsey.CliqueScale
