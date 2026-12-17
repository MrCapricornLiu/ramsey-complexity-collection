module
public import Ramsey.Transversal.Compress
public import Ramsey.Transversal.ScalesNumbers

/-! # Choosing the number of prefix positions -/
@[expose] public section
noncomputable section
open Finset Real
open scoped Classical BigOperators
namespace Ramsey.Transversal

namespace Trim

variable {I V : Type} [Fintype I] [Fintype V] {m r t K : ℕ} {δ ρ u : ℝ}
  {D : I → I → V → V → Prop} {w : I → V → ℝ} {S : Finset I} {i : I}

open Filter

theorem cutoff {C c : ℝ} (hC : 0 ≤ C) (h : C < c) (hc : c < 1/8) :
    ∃ p : ℕ, ∀ᶠ m : ℕ in atTop, ∃ M : ℕ, C*m^2 ≤ c*M^2 ∧
      ∀ t : ℕ, t ≤ M → ∃ r : ℕ,
        m = r+t+1 ∧ 1 ≤ r ∧ m ≤ p*r ∧ 1 ≤ c*((r:ℝ)+t-M) := by
  have hp := hC.trans_lt h
  let s := (c-C)/(4*c)
  have hs : 0 < s := by unfold s; exact div_pos (by linarith) (by positivity)
  have hsc : s*(4*c) = c-C := div_mul_cancel₀ _ (by positivity)
  have hs1 : s ≤ 1 := le_of_mul_le_mul_right
    (by rw [hsc,one_mul]; linarith) (by positivity : 0 < 4*c)
  have hq : C ≤ c*(1-s)^2 := by nlinarith only [hsc,h,mul_nonneg hp.le (sq_nonneg s)]
  let p := ⌈2/s⌉₊
  have hps : 2 ≤ p*s := (div_le_iff₀ hs).mp (Nat.le_ceil _)
  refine ⟨p,?_⟩
  have ht : Tendsto (fun m : ℕ => (m:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  filter_upwards [ht.eventually_ge_atTop (4/s),ht.eventually_ge_atTop (2/(c*s))]
    with m hm hm'
  have h₁ : 4 ≤ s*m := (div_le_iff₀' hs).mp hm
  have h₂ : 2 ≤ (c*s)*m := (div_le_iff₀' (by positivity : 0 < c*s)).mp hm'
  let M := ⌈(1-s)*m⌉₊
  have hM : (1-s)*m ≤ (M:ℝ) := Nat.le_ceil _
  have hM0 := mul_nonneg (sub_nonneg.mpr hs1) (Nat.cast_nonneg (α := ℝ) m)
  have hM' : (M:ℝ) ≤ (1-s)*m+1 := (Nat.ceil_lt_add_one hM0).le
  refine ⟨M,?_,?_⟩
  · apply (mul_le_mul_of_nonneg_right hq (sq_nonneg (m:ℝ))).trans
    rw [mul_assoc,← mul_pow]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hM0 hM 2) hp.le
  intro t htm
  have h3 : M+2 ≤ m := by
    have h4 : (M:ℝ)+2 ≤ m := by linarith only [h₁,hM']
    exact_mod_cast h4
  let r := m-t-1
  have hr : m = r+t+1 := by unfold r; omega
  have hx : (m:ℝ) = r+t+1 := by exact_mod_cast hr
  have h5 : s*m/2 ≤ r := by
    linarith only [hM',h₁,hx,show (t:ℝ) ≤ M by exact_mod_cast htm]
  refine ⟨r,hr,by omega,?_,?_⟩
  · have h6 : (m:ℝ) ≤ p*r := by
      linarith only [mul_le_mul_of_nonneg_right hps (Nat.cast_nonneg m),
        mul_le_mul_of_nonneg_left h5 (Nat.cast_nonneg p)]
    exact_mod_cast h6
  linarith only [h₂,mul_le_mul_of_nonneg_left hM' hp.le,
    congrArg (fun z => c*z) hx,hc]

theorem capacity (hm : 0 < m) (hr : 100000*(m:ℝ)^5 ≤ (2:ℝ)^r) :
    3*(m:ℝ) ≤ (2:ℝ)^r * (1/(100*m))^2 := by
  have hp : 1 ≤ (m:ℝ) := by exact_mod_cast hm
  apply (le_trans _ (mul_le_mul_of_nonneg_right hr (by positivity)))
  field_simp
  nlinarith [one_le_pow₀ hp (n := 2), mul_le_mul_of_nonneg_right
    (one_le_pow₀ hp (n := 2)) (Nat.cast_nonneg m)]

lemma standard {g : BitsGraph V} {c : ℝ} (hm : 1 ≤ m) (hv : Fintype.card V = 2^m)
    (ha : Admissible g D) (hsg : scaleGood g m r c)
    (ht : m = r+t+1) (hk : Fintype.card I ≤ 3*m) :
    ∃ K δ, Setup D K r t (1/(100*m^2)) δ (1/(100*m)) := by
  obtain ⟨K,δ,hK,hK',hδ,hacc,hfill⟩ := hsg.1
  have hp : 1 ≤ (m:ℝ) := by exact_mod_cast hm
  have hkm : (Fintype.card I:ℝ) ≤ 3*m := by exact_mod_cast hk
  have hm0 : (0:ℝ) < m := by linarith
  refine ⟨K,δ,by rw [hv,ht],hK,hK',by positivity,hδ,?_,?_,?_,ha.1,hfill _ D ha⟩
  · apply lt_of_le_of_lt (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (Nat.cast_nonneg _) hkm 2) (by norm_num : (0:ℝ) ≤ 32)) hδ.le)
    rw [lt_div_iff₀ (by positivity)]
    linarith only [hacc,show 0 ≤ (m:ℝ)^4*δ by positivity]
  · apply (mul_le_mul_of_nonneg_right
      (show (t:ℝ) ≤ m by exact_mod_cast (show t ≤ m by omega)) (by positivity)).trans
    field_simp
    exact le_rfl
  · rw [div_le_div_iff₀ (by positivity) (by positivity)]
    linarith

end Trim
end Ramsey.Transversal
