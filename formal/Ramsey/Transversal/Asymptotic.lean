module
public import Ramsey.Transversal.AsymptoticBounds

/-! # A uniform power range for the transversal count

The two initial exponential errors cost at most 1/x each for x = n^b.
The list errors in the count cost at most 32/x. Half the remaining
entropy gap absorbs these errors and half absorbs the added one.
-/

@[expose] public section
noncomputable section
open Real Filter
namespace Ramsey.Transversal
namespace AsymptoticProof

variable {n N k : ℕ} {η c L κ u x : ℝ}

namespace Large

private theorem exp_error (h : Large n N κ x) (hk : (k:ℝ) ≤ x) {y : ℝ}
    (hy : 2 * log x ≤ y) : k * exp (-y) ≤ 1/x := by
  calc
    _ ≤ x * exp (-(2 * log x)) :=
      mul_le_mul hk (exp_le_exp.mpr (neg_le_neg hy)) (exp_pos _).le h.x_pos.le
    _ = _ := by
      have hx := h.x_pos
      rw [exp_neg,two_mul,exp_add,exp_log hx]
      field_simp

private theorem decay (h : Large n N κ x) : 2*log x ≤ κ^3*bits n/2048 := by
  rw [h.log_x]
  linarith only [mul_le_mul_of_nonneg_left
    (log_le_bits (zero_le_one.trans h.log_lo)) (pow_nonneg h.pos.le 3)]

theorem tilt_bound (h : Large n N κ x) (hk : (k:ℝ) ≤ x) :
    k * exp (-(κ^3*bits n/64)) ≤ 1/x := by
  apply h.exp_error hk
  linarith only [h.decay,mul_nonneg (pow_nonneg h.pos.le 3) (zero_le_one.trans h.m_one)]

theorem defect_bound (h : Large n N κ x) (hk : (k:ℝ) ≤ x) :
    defect k (bits n) κ (delta N) (rho N) ≤ 33/x := by
  have ht : k * exp (-(κ^2*bits n/1024)) ≤ 1/x := by
    apply h.exp_error hk
    have hκ : κ^3 ≤ κ^2 :=
      pow_le_pow_of_le_one h.pos.le (by linarith only [h.small]) (by decide)
    have hm := zero_le_one.trans h.m_one
    linarith only [h.decay,mul_le_mul_of_nonneg_right hκ hm,mul_nonneg (sq_nonneg κ) hm]
  have he : k * (32*(k:ℝ)^2*delta N/rho N) = 32*((k:ℝ)^3 * (1/(N:ℝ)^4)) := by
    have hN := h.N_pos
    unfold delta rho
    field_simp
  unfold defect
  rw [he,show 33/x = 33*(1/x) by ring]
  linarith only [ht,h.monomial hk (by decide : 3+1 ≤ 4)]

/-- The logarithmic lower bound on z + 1 gives at least twice the
required count, which itself is at least one. -/
theorem count (h : Large n N κ x) (hη : η < 1)
    (hk : 1 ≤ k) (hk' : (k:ℝ) ≤ x)
    (h₁ : 33/x ≤ (η-u)/2) (h₂ : 1 ≤ (η-u)/2 * log n) (z : ℕ)
    (hz : (1-u-defect k (bits n) κ (delta N) (rho N))*k*log n ≤ log ((z:ℝ)+1)) :
    (n:ℝ)^((1-η)*(k:ℝ)) ≤ (z:ℝ) := by
  have hn : (1:ℝ) ≤ n := by exact_mod_cast h.many.le
  have hp := h.n_pos
  have hkr : (1:ℝ) ≤ k := by exact_mod_cast hk
  have hgap : log 2 ≤ (η-u-defect k (bits n) κ (delta N) (rho N))*k*log n := calc
    _ ≤ 1 := log_two_le
    _ ≤ (η-u)/2 * log n := h₂
    _ ≤ (η-u)/2 * log n * k := le_mul_of_one_le_right (zero_le_one.trans h₂) hkr
    _ = (η-u)/2 * k * log n := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (by linarith only [h.defect_bound hk',h₁]) (by positivity))
      (zero_le_one.trans h.log_lo)
  have hdouble : 2*(n:ℝ)^((1-η)*(k:ℝ)) ≤ (z:ℝ)+1 := by
    apply (log_le_log_iff (by positivity) (by positivity)).mp
    rw [log_mul (by norm_num) (by positivity),log_rpow hp]
    linarith only [hgap,hz]
  have hbase := one_le_rpow hn (mul_nonneg (sub_nonneg.mpr hη.le) (Nat.cast_nonneg k))
  linarith only [hbase,hdouble]

theorem enough (h : Large n N κ x) (hs : Slack η c L κ u) (hη : η < 1)
    (ht : 1/x + (1-1/L)/u < 1)
    (h₁ : 33/x ≤ (η-u)/2) (h₂ : 1 ≤ (η-u)/2 * log n)
    (hk : 1 ≤ k) (hk' : (k:ℝ) ≤ x) :
    Enough n k (lists N) (tests N) η c L κ u (delta N) (rho N) (cap N κ) :=
  ⟨h.ctrl hk hk',h.room,h.tests_pos,h.accuracy,h.large_list,⟨hs.lambda,hs.cost,hs.room⟩,
    (add_le_add_left (h.tilt_bound hk') _).trans_lt ht,h.law,h.count hη hk hk' h₁ h₂⟩

end Large
end AsymptoticProof

/-- The position exponent b can be fixed before the polynomial ambient
size bound. The starting list length may depend on its exponent p. -/
def WideAsymptotic : Prop :=
  ∀ η c : ℝ, 0 < η → η < 1 → 0 ≤ c → c < threshold η →
    ∃ b : ℝ, 0 < b ∧ ∀ p : ℕ, ∀ᶠ n : ℕ in atTop,
      ∃ (K T : ℕ) (L κ u δ ρ U : ℝ),
        (∀ w : ℕ, n ≤ w → w ≤ n^p → failure w K T δ ≤ 1/(n:ℝ)) ∧
        ∀ k : ℕ, 1 ≤ k → (k:ℝ) ≤ (n:ℝ)^b →
          Enough n k K T η c L κ u δ ρ U

theorem wide_asymptotic : WideAsymptotic := by
  intro η c hη hη' hc h
  obtain ⟨L,κ,u,hs⟩ := AsymptoticProof.slack hη hc h
  let b := κ^3/4096
  have hκ := hs.pos
  have hb : 0 < b := by unfold b; positivity
  have hx : Tendsto (fun n : ℕ => (n:ℝ)^b) atTop atTop :=
    (tendsto_rpow_atTop hb).comp tendsto_natCast_atTop_atTop
  have hl : Tendsto (fun n : ℕ => log n) atTop atTop :=
    tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hg : 0 < (η-u)/2 := by linarith only [hs.gap]
  have ht : 0 < 1-(1-1/L)/u := sub_pos.mpr hs.tilt
  refine ⟨b,hb,fun p => ?_⟩
  filter_upwards [AsymptoticProof.large hs.pos hs.small,hx.eventually_ge_atTop (p:ℝ),
    hx.eventually_gt_atTop (1/(1-(1-1/L)/u)),hx.eventually_ge_atTop (33/((η-u)/2)),
    hl.eventually_ge_atTop (1/((η-u)/2))] with n hn hp hr hc' hl'
  obtain ⟨N,hN⟩ := hn
  have hpN : p ≤ N := Nat.cast_le.mp (hp.trans hN.lo)
  have h₁ : 33/(n:ℝ)^b ≤ (η-u)/2 := by
    rw [div_le_iff₀ hN.x_pos,mul_comm]
    exact (div_le_iff₀ hg).mp hc'
  have h₂ : 1 ≤ (η-u)/2 * log n := by
    rw [mul_comm]
    exact (div_le_iff₀ hg).mp hl'
  have h₃ : 1/(n:ℝ)^b + (1-1/L)/u < 1 := by
    rw [← lt_sub_iff_add_lt,div_lt_iff₀ hN.x_pos,mul_comm]
    exact (div_lt_iff₀ ht).mp hr
  exact ⟨_,_,_,_,_,_,_,_,fun _ hnw hw => hN.law_in hpN hnw hw,
    fun _ hk hk' => hN.enough hs hη' h₃ h₁ h₂ hk hk'⟩

theorem asymptotic : AsymptoticGoal := by
  intro η c hη hη' hc h
  obtain ⟨b,hb,hs⟩ := wide_asymptotic η c hη hη' hc h
  refine ⟨b,hb,?_⟩
  filter_upwards [hs 1] with n hn
  obtain ⟨K,T,L,κ,u,δ,ρ,U,_,ht⟩ := hn
  exact ⟨K,T,L,κ,u,δ,ρ,U,ht⟩

end Ramsey.Transversal
