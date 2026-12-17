module
public import Ramsey.UniformMatrix.Finite

/-! # From a size-sensitive sum bound to every polynomial scale -/

@[expose] public section
noncomputable section
open Finset
open scoped Classical BigOperators
namespace Ramsey.UniformMatrix

open Real

private theorem normalize {b c m r ε : ℝ}
    (hm : 0 < m) (hb : m ≤ b) (hc : m ≤ c)
    (hr : 0 ≤ r) (he : 0 ≤ ε) (h : 2*r^2 ≤ ε^2*m) :
    r * √(b*c*(b+c)) ≤ ε * (b*c) := by
  have hb' := hm.trans_le hb
  have hc' := hm.trans_le hc
  have hp : m*(b+c) ≤ 2*(b*c) := by
    linarith only [mul_le_mul_of_nonneg_left hc hb'.le, mul_le_mul_of_nonneg_right hb hc'.le]
  refine (sq_le_sq₀ (by positivity) (by positivity)).mp ?_
  rw [mul_pow, sq_sqrt (by positivity)]
  calc
    _ = (2*r^2) * ((b*c*(b+c))/2) := by ring
    _ ≤ ε^2*m * ((b*c*(b+c))/2) := mul_le_mul_of_nonneg_right h (by positivity)
    _ = (ε^2*(b*c)/2) * (m*(b+c)) := by ring
    _ ≤ (ε^2*(b*c)/2) * (2*(b*c)) := mul_le_mul_of_nonneg_left hp (by positivity)
    _ = _ := by ring

private theorem scale_inequality {N a b : ℝ} (hn : 1 ≤ N) (ha : 0 < a) (hb : a ≤ b)
    (hbig : 200 ≤ N^(a/4)) :
    2 * (8*(N^(a/8))^2 + 2*N^(a/8))^2 ≤ (N^(-b/8))^2 * N^b := by
  let t := N^(a/8)
  have hn' : 0 < N := by linarith
  have ht : 1 ≤ t := one_le_rpow hn (by positivity)
  have ht' : 200 ≤ t^2 := by
    unfold t
    rw [← rpow_mul_natCast hn'.le, show a/8*(↑(2:ℕ) : ℝ) = a/4 by norm_num; ring]
    exact hbig
  calc
    _ ≤ 2 * (10*t^2)^2 := by
      have hp : 8*t^2 + 2*t ≤ 10*t^2 := by nlinarith
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by unfold t; positivity) hp 2) (by norm_num)
    _ = 200*t^4 := by ring
    _ ≤ t^2*t^4 := mul_le_mul_of_nonneg_right ht' (by positivity)
    _ = N^(3*a/4) := by
      unfold t
      rw [← pow_add, ← rpow_mul_natCast hn'.le]
      congr 1
      norm_num
      ring
    _ ≤ N^(3*b/4) := rpow_le_rpow_of_exponent_le hn (by linarith)
    _ = _ := by
      rw [← rpow_mul_natCast hn'.le, ← rpow_add hn']
      congr 1
      norm_num
      ring

/-- The same witnesses work for all larger scales. No union over exponents is needed. -/
theorem all_of_balanced {V : Type} {g : BitsGraph V} {c : Bool} {n : ℕ} {a : ℝ}
    (hn : 1 ≤ (n:ℝ)) (ha : 0 < a) (hbig : 200 ≤ (n:ℝ)^(a/4))
    (h : Balanced g c (8*((n:ℝ)^(a/8))^2 + 2*(n:ℝ)^(a/8))) :
    AllScales g c n a := by
  intro R hR
  obtain ⟨M, hm, hM⟩ := h R hR
  refine ⟨M, hm, ?_⟩
  intro b hb B C hB hC
  have hn' : 0 < (n:ℝ) := by linarith
  have hpow : 0 < (n:ℝ)^b := by positivity
  have hB' : 0 < B.card := by exact_mod_cast hpow.trans_le hB
  have hC' : 0 < C.card := by exact_mod_cast hpow.trans_le hC
  rw [← expect_product', expect_eq_sum_div_card, card_product, Nat.cast_mul, abs_div,
    abs_of_pos (by positivity : 0 < (B.card : ℝ) * C.card), div_le_iff₀ (by positivity)]
  exact (hM B C hB' hC').trans (normalize hpow hB hC (by positivity) (by positivity)
    (scale_inequality hn ha hb hbig))

theorem at_base {V : Type} {g : BitsGraph V} {c : Bool} {n : ℕ} {a : ℝ}
    (h : AllScales g c n a) : Compensates g c ((n:ℝ)^a) ((n:ℝ)^(-a/8)) := by
  intro R hR
  obtain ⟨M, hm, hM⟩ := h R hR
  exact ⟨M, hm, hM a le_rfl⟩

end Ramsey.UniformMatrix
