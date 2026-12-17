module
public import Ramsey.ReserveJanson.Reverse
public import Ramsey.ReserveJanson.Simultaneous
public import Ramsey.SimpleModel

/-! # Uniform exclusion of prepared covers at k = 3m

The estimate holds at once for both colours and for all choices of the
forbidden cells, buckets, masks, codes and auxiliary distributions that
meet the preparation conditions. It applies to the XOR model and to the
uniform labelled simple graph.
-/

@[expose] public section
noncomputable section
open Filter Finset Real
open scoped Classical BigOperators
namespace Ramsey.ReserveJanson

theorem masks_fit : ∀ᶠ m : ℕ in atTop, (3 * m) ^ 3 ≤ 2 ^ m := by
  have h := (tendsto_pow_const_div_const_pow_of_one_lt 3
    (by norm_num : (1 : ℝ) < 2)).eventually_le_const (by norm_num : (0 : ℝ) < 1 / 27)
  filter_upwards [h] with m hm
  have he : (3 * (m : ℝ)) ^ 3 ≤ 2 ^ m := by
    linarith only [(div_le_iff₀ (by positivity : (0 : ℝ) < 2 ^ m)).mp hm]
  exact_mod_cast he

theorem graph : GraphGoal := by
  intro C d lam τ γ ζ q L hC ht hl hg hz hz' hq ε he
  filter_upwards [eventually_ge_atTop 1, masks_fit, hq, growth C d lam τ γ ζ hC ht hl hg hz,
    (fades ζ q L hz hz' hq).eventually_le_const he] with m hm hk hb hs hε
  intro V _ _ hv
  have hq' : q m + 1 ≤ 2 ^ m := by
    have h₂ := (Nat.mul_le_mul_right (q m) (show 2 ≤ 3 * m by omega)).trans hb.1
    have hp : 0 < 2 ^ m := by positivity
    omega
  have hL : 0 < L m := Nat.cast_pos.mp (lt_of_lt_of_le (by positivity) hb.2)
  obtain ⟨hcut,hP,hA,hr,hcost⟩ := hs
  exact (graph_finite m (3 * m) (q m) (L m) (cutoff m τ) (fullSize m C d)
    (localFloor m lam) (factor m lam τ) (largeError m γ) (tolerance m ζ)
    hb.1 hq' hk hL hcut hP (by unfold factor; positivity) (by unfold largeError; positivity)
    hA hr hcost (by unfold tolerance; positivity) V hv).trans hε

theorem simple_graph : SimpleGoal := by
  intro C d lam τ γ ζ q L hC ht hl hg hz hz' hq ε he
  filter_upwards [graph C d lam τ γ ζ q L hC ht hl hg hz hz' hq ε he] with m hm
  intro V _ _ hv
  rw [← expect_simple]
  have h (g : BitsGraph V) : (fun u v => decide ((simple g).Adj u v)) = edge g := by
    funext u v
    simp [simple_adj]
  simp only [h]
  exact hm V hv

end Ramsey.ReserveJanson
