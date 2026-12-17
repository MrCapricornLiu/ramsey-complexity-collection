module
public import Ramsey.Transversal.AsymptoticGoal

/-! # Fixed margins and the scale of the list parameters -/

@[expose] public section
noncomputable section
open Real Filter
namespace Ramsey.Transversal.AsymptoticProof

variable {η c L κ u x : ℝ} {n N : ℕ}

structure Slack (η c L κ u : ℝ) : Prop where
  lambda : 1 < L
  pos : 0 < κ
  small : κ ≤ 1/2
  cost : 0 < u
  gap : u < η
  room : 1/L + L*(2*c) + 4*κ < 1
  tilt : (1-1/L)/u < 1

/-- Move strictly inside the threshold before choosing the cost parameter. -/
theorem slack (hη : 0 < η) (hc : 0 ≤ c) (h : c < threshold η) :
    ∃ L κ u : ℝ, Slack η c L κ u := by
  let y := min η (1/2)
  have hy : 0 < y := lt_min hη (by norm_num)
  have hy' : y ≤ 1/2 := min_le_right _ _
  have hyη : y ≤ η := min_le_left _ _
  change c < y*(1-y)/2 at h
  let s := min (y/2) ((y*(1-y)-2*c)/4)
  have hs : 0 < s := lt_min (by positivity) (by linarith)
  have hs₁ : s ≤ y/2 := min_le_left _ _
  have hs₂ : s ≤ (y*(1-y)-2*c)/4 := min_le_right _ _
  let d := y-s
  have hd : 0 < d := by unfold d; linarith
  have hdη : d < η := by unfold d; linarith
  have hd₁ : d < 1 := by unfold d; linarith
  have hd₂ : 2*c < d*(1-d) := by
    have h₁ : d*(1-y) ≤ d*(1-d) :=
      mul_le_mul_of_nonneg_left (by unfold d; linarith) hd.le
    refine lt_of_lt_of_le ?_ h₁
    unfold d
    linarith only [hs₂,h,mul_nonneg hs.le hy.le]
  let L := 1/(1-d)
  have hL : 1 < L := (lt_div_iff₀ (by linarith : 0 < 1-d)).mpr (by linarith)
  have hL' : 1/L = 1-d := by simp [L]
  have hLc : L*(2*c) < d := by
    unfold L
    rw [div_mul_eq_mul_div,one_mul,div_lt_iff₀ (sub_pos.mpr hd₁)]
    exact hd₂
  let u := (d+η)/2
  let κ := (d-L*(2*c))/8
  have hu : 0 < u := by unfold u; positivity
  refine ⟨L,κ,u,hL,?_,?_,hu,?_,?_,?_⟩
  · unfold κ
    linarith
  · have : 0 ≤ L*(2*c) := mul_nonneg (by linarith) (by positivity)
    unfold κ
    linarith
  · unfold u
    linarith
  · unfold κ
    linarith
  · rw [div_lt_one hu,hL']
    unfold u
    linarith

/-- The common base N is an integer. Only the two bounds x ≤ N ≤ x²
are needed, so rounding is independent of the number of positions. -/
structure Large (n N : ℕ) (κ x : ℝ) : Prop where
  many : 1 < n
  pos : 0 < κ
  small : κ ≤ 1/2
  big : 24576 ≤ x
  lo : x ≤ N
  hi : (N:ℝ) ≤ x^2
  log_x : log x = κ^3/4096 * log n
  log_lo : 1 ≤ log n
  log_hi : log n ≤ (N:ℝ)^2
  bits_small : 1 / bits n ≤ κ/64
  floor : -log κ ≤ κ/64 * log n
  drift : 1/x ≤ κ/128

theorem log_two_le : log 2 ≤ 1 := by
  linarith [log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)]

theorem log_le_bits (hl : 0 ≤ log n) : log n ≤ bits n := by
  unfold bits
  rw [le_div_iff₀ (log_pos (by norm_num : (1:ℝ) < 2))]
  simpa using mul_le_mul_of_nonneg_left log_two_le hl

theorem large (hκ : 0 < κ) (hκ' : κ ≤ 1/2) :
    ∀ᶠ n : ℕ in atTop, ∃ N, Large n N κ ((n:ℝ)^(κ^3/4096)) := by
  let b := κ^3/4096
  have hb : 0 < b := by unfold b; positivity
  have hx : Tendsto (fun n : ℕ => (n:ℝ)^b) atTop atTop :=
    (tendsto_rpow_atTop hb).comp tendsto_natCast_atTop_atTop
  have hl : Tendsto (fun n : ℕ => log n) atTop atTop :=
    tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [eventually_gt_atTop 1, hx.eventually_ge_atTop 24576,
    hx.eventually_ge_atTop (1/b), hx.eventually_ge_atTop (1/(κ/128)),
    hl.eventually_ge_atTop 1, hl.eventually_ge_atTop (1/(κ/64)),
    hl.eventually_ge_atTop (-log κ / (κ/64))] with n hn hbig hb' hdrift hlog hm hf
  let x := (n:ℝ)^b
  let N := ⌊x^2⌋₊
  have hn' : 0 < (n:ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hx' : 0 < x := by unfold x; positivity
  have h₁ : 24576 ≤ x := hbig
  have h₂ : x ≤ (N:ℝ) := by
    have h : x^2 < (N:ℝ)+1 := Nat.lt_floor_add_one _
    nlinarith only [h,h₁,mul_le_mul_of_nonneg_right h₁ hx'.le]
  have he : log x = b * log n := log_rpow hn' _
  have hm' : 1 ≤ bits n := hlog.trans (log_le_bits (by linarith))
  refine ⟨N,hn,hκ,hκ',h₁,h₂,Nat.floor_le (by positivity),he,hlog,?_,?_,?_,?_⟩
  · have h₃ : log x ≤ x := by linarith [log_le_sub_one_of_pos hx']
    calc
      log n = (1/b) * log x := by rw [he]; field_simp
      _ ≤ x * x := mul_le_mul hb' h₃ (log_nonneg (by linarith only [h₁])) hx'.le
      _ = x^2 := (sq x).symm
      _ ≤ (N:ℝ)^2 := pow_le_pow_left₀ hx'.le h₂ _
  · rw [div_le_iff₀ (zero_lt_one.trans_le hm'),mul_comm]
    exact (div_le_iff₀ (by positivity : 0 < κ/64)).mp
      (hm.trans (log_le_bits (by linarith)))
  · rw [mul_comm]
    exact (div_le_iff₀ (by positivity : 0 < κ/64)).mp hf
  · rw [div_le_iff₀ hx',mul_comm]
    exact (div_le_iff₀ (by positivity : 0 < κ/128)).mp hdrift

namespace Large

theorem x_pos (h : Large n N κ x) : 0 < x := by linarith only [h.big]

theorem N_one (h : Large n N κ x) : (1:ℝ) ≤ N := by linarith only [h.big,h.lo]

theorem n_pos (h : Large n N κ x) : (0:ℝ) < n := by
  exact_mod_cast (zero_lt_one.trans h.many)

theorem m_one (h : Large n N κ x) : 1 ≤ bits n := h.log_lo.trans
  (log_le_bits (zero_le_one.trans h.log_lo))

theorem cube (h : Large n N κ x) : κ^3 ≤ κ := by
  simpa using pow_le_of_le_one h.pos.le (show κ ≤ 1 by linarith only [h.small])
    (show (3:ℕ) ≠ 0 by decide)

end Large
end Ramsey.Transversal.AsymptoticProof
