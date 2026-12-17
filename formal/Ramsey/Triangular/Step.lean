module
public import Ramsey.Triangular.Binomial

/-! # What suffices for an admissible local plan -/

@[expose] public section
noncomputable section
open scoped Classical BigOperators
open Function Finset Filter
namespace Ramsey.Triangular

open Guards

def change (t n k : ℕ) := ((k:ℝ)-2)*(4*bits t - Real.logb 2 n)

namespace Scale
variable {t r n : ℕ} {D A : ℝ} (s : Scale t r n D A)
include s

theorem unit {k : ℕ} {v u q : ℝ}
    (hk : 2 ≤ k) (hkt : k ≤ t)
    (hx : v ≤ two (-(r:ℝ)*edges t + q))
    (hc : change t n k + u + q ≤ 2*loss t r A) :
    growth t n k * two (1 - edges t + u) * v ≤ two (-8*(r:ℝ)-10*bits t) := by
  have hg : 0 ≤ growth t n k := by unfold growth; positivity
  apply le_trans (mul_le_mul_of_nonneg_left hx (mul_nonneg hg (tp _).le))
  apply le_trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (s.choices hk hkt) (tp _).le) (tp _).le)
  rw [←ta, ←ta]
  apply tm
  unfold change at hc
  linarith only [hc,s.paid,s.rp,s.left]

theorem rare {P : Labels (Fin n) t r → Site n → Prop}
    (hx : ∀ S, S.card = t →
      (𝔼 x, mark (P x S)) ≤ two (-(r:ℝ)*edges t - 10*r*t)) :
    (∑ S ∈ univ.powersetCard t, 𝔼 x, mark (P x S)) *
      two (-edges t) ≤ 1 / (t:ℝ)^6 := by
  have hb : (∑ S ∈ (univ : Site n).powersetCard t, 𝔼 x, mark (P x S)) ≤
      (n.choose t:ℝ) * two (-(r:ℝ)*edges t - 10*r*t) := by
    have he := sum_le_sum (s := (univ : Site n).powersetCard t) (f := fun S =>
      𝔼 x, mark (P x S)) (g := fun _ => two (-(r:ℝ)*edges t - 10*r*t))
        (fun S hS => hx S (mem_powersetCard.mp hS).2)
    simpa [card_powersetCard] using he
  rw [le_div_iff₀ (pow_pos s.hp _)]
  have hd := hb.trans (mul_le_mul_of_nonneg_right s.tot (tp _).le)
  refine le_trans (mul_le_mul (mul_le_mul_of_nonneg_right hd (tp _).le)
    (power_bits t 6) (pow_nonneg s.hp.le _) (mul_nonneg (mul_nonneg (tp _).le (tp _).le) (tp _).le)) ?_
  rw [←ta,←ta,←ta,←tz]
  apply tm
  norm_num
  linarith only [s.bits_lt, mul_le_mul_of_nonneg_right s.rp s.hp.le,s.hp]

theorem single {k : ℕ} (hk : 2 ≤ k) (hr : r = 1) :
    change t n k + (k:ℝ)*(16*bits t) + (((k:ℝ)-2)*t - (k:ℝ)^2/2 +
      3*(k:ℝ)/2 + D*(bits t)^2) ≤ 2*loss t r A := by
  subst r
  have h₁ : (t:ℝ) ≤ Real.logb 2 n := by have hl := s.log_base; norm_num [alpha] at hl; linarith
  have h₂ := mul_le_mul_of_nonneg_left h₁
    (sub_nonneg.mpr (show (2:ℝ) ≤ k by exact_mod_cast hk))
  have hd : D + 1000 ≤ A := by
    have h := s.high
    have hh : margin D ≤ margin D ^ 2 := by nlinarith
    have hm : D ≤ margin D := by unfold margin; linarith [s.d]
    linarith [s.big]
  have h₃ := mul_le_mul_of_nonneg_right hd (sq_nonneg (bits t))
  have h₄ := mul_le_mul_of_nonneg_right s.left (Nat.cast_nonneg k : (0:ℝ) ≤ k)
  unfold change
  have h₅ := s.lost
  unfold loss at h₅ ⊢
  norm_num at h₅ ⊢
  linarith only [s.left,h₂,h₃,h₄,h₅,sq_nonneg ((k:ℝ)-22*bits t),sq_nonneg (bits t)]

end Scale

end Ramsey.Triangular
