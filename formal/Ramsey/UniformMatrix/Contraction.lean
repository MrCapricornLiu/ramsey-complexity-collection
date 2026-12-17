module
public import Ramsey.UniformMatrix.Support

/-! # Coordinatewise contraction for the expected maximum over compact tests -/

@[expose] public section
noncomputable section
open Finset
open scoped Classical BigOperators
namespace Ramsey.UniformMatrix

variable {E : Type} [Fintype E] {K : Set (E → ℝ)}

def probe (φ : E → ℝ → ℝ) (w : E → Bool) (u : E → ℝ) : ℝ :=
  ∑ j, spin (w j) * φ j (u j)

theorem probe_continuous {φ : E → ℝ → ℝ} (hφ : ∀ i, Continuous (φ i)) (w : E → Bool) :
    Continuous (probe φ w) :=
  continuous_finsetSum _ fun j _ => continuous_const.mul ((hφ j).comp (continuous_apply j))

private theorem probe_pair {φ ψ : E → ℝ → ℝ} {i : E}
    (hφ : ∀ x y, |φ i x - φ i y| ≤ |x-y|)
    (hψ : ∀ x, ψ i x = x) (he : ∀ j, j ≠ i → φ j = ψ j)
    (w : E → Bool) (u v : E → ℝ) :
    probe φ w u + probe φ (toggle i w) v ≤
      probe ψ w u + probe ψ (toggle i w) v ∨
    probe φ w u + probe φ (toggle i w) v ≤
      probe ψ w v + probe ψ (toggle i w) u := by
  have hi : spin (w i) * φ i (u i) + spin (toggle i w i) * φ i (v i) ≤
      |spin (w i) * (u i - v i)| := by
    rw [show toggle i w i = !(w i) by simp [toggle], spin_not, neg_mul,
      ← sub_eq_add_neg, ← mul_sub]
    refine (le_abs_self _).trans ?_
    rw [abs_mul, abs_mul, abs_spin, one_mul, one_mul]
    exact hφ _ _
  unfold probe
  simp only [← sum_add_distrib]
  by_cases hs : 0 ≤ spin (w i) * (u i - v i)
  · left
    refine sum_le_sum fun j _ => ?_
    by_cases h : j = i
    · subst j
      rw [hψ, hψ]
      apply hi.trans
      rw [abs_of_nonneg hs, show toggle i w i = !(w i) by simp [toggle], spin_not]
      exact le_of_eq (by ring)
    · rw [he j h]
  · right
    refine sum_le_sum fun j _ => ?_
    by_cases h : j = i
    · subst j
      rw [hψ, hψ]
      apply hi.trans
      rw [abs_of_nonpos (le_of_not_ge hs), show toggle i w i = !(w i) by simp [toggle], spin_not]
      exact le_of_eq (by ring)
    · simp [he j h, toggle, h, add_comm]

private theorem contract_one (hk : IsCompact K) (hne : K.Nonempty)
    {φ ψ : E → ℝ → ℝ} {i : E} (hc : ∀ j, Continuous (φ j)) (hd : ∀ j, Continuous (ψ j))
    (hφ : ∀ x y, |φ i x - φ i y| ≤ |x-y|)
    (hψ : ∀ x, ψ i x = x) (he : ∀ j, j ≠ i → φ j = ψ j) :
    (𝔼 w, peak K (probe φ w)) ≤ 𝔼 w, peak K (probe ψ w) := by
  have hp (w : E → Bool) :
      peak K (probe φ w) + peak K (probe φ (toggle i w)) ≤
        peak K (probe ψ w) + peak K (probe ψ (toggle i w)) := by
    obtain ⟨u, hu, eu⟩ := attain_peak hk hne (probe_continuous hc w)
    obtain ⟨v, hv, ev⟩ := attain_peak hk hne (probe_continuous hc (toggle i w))
    rw [← eu, ← ev]
    rcases probe_pair hφ hψ he w u v with h | h
    · exact h.trans (add_le_add (le_peak hk (probe_continuous hd _) hu)
        (le_peak hk (probe_continuous hd _) hv))
    · exact h.trans (add_le_add (le_peak hk (probe_continuous hd _) hv)
        (le_peak hk (probe_continuous hd _) hu))
  have havg := expect_le_expect (s := univ) (fun w _ => hp w)
  rw [expect_add_distrib, expect_add_distrib,
    expect_toggle i (fun w => peak K (probe φ w)),
    expect_toggle i (fun w => peak K (probe ψ w))] at havg
  linarith only [havg]

/-- Each coordinate may be contracted differently. In particular one can simultaneously
restrict to a fixed orientation and take the positive part before pairing with signs. -/
theorem contract (hk : IsCompact K) (hne : K.Nonempty)
    (φ : E → ℝ → ℝ) (hc : ∀ i, Continuous (φ i))
    (hφ : ∀ i x y, |φ i x - φ i y| ≤ |x-y|) :
    (𝔼 w, peak K (probe φ w)) ≤ complexity K := by
  let f := fun (S : Finset E) (i : E) (x : ℝ) => if i ∈ S then φ i x else x
  have hf (S : Finset E) (i : E) : Continuous (f S i) := by
    by_cases hi : i ∈ S
    · simpa [f, hi] using hc i
    · simp [f, hi]
      exact continuous_id
  have h (S : Finset E) : (𝔼 w, peak K (probe (f S) w)) ≤ complexity K := by
    induction S using Finset.induction_on with
    | empty =>
      simp [f]
      exact le_rfl
    | @insert i S hi ih =>
      refine le_trans (contract_one (i := i) hk hne (hf (insert i S)) (hf S) ?_ ?_ ?_) ih
      · simpa [f] using hφ i
      · simp [f, hi]
      · intro j hj
        simp [f, hj]
  simpa [f] using h univ

end Ramsey.UniformMatrix
