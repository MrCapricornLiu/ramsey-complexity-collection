module
public import Ramsey.Triangular.Local

/-! # Small-projection tests and bounds for the local events -/

@[expose] public section
noncomputable section
open scoped Classical BigOperators
open Function Finset Filter
namespace Ramsey.Triangular

open Guards
variable {t r n : ℕ}

def localTest (P : Shield t r n) (S J : Site n) (x : Labels (Fin n) t r) : Prop :=
  (free x S ∧ regular x S) ∧ (short t J.card → P.ok J x)

theorem weight_project {S J : Site n} (h : J ⊆ S) (x : Labels (Fin n) t r) :
    condAvg J x (fun z => mark (free z S ∧ regular z S)) *
      two (r*edges t + 17/36 * (Z x J:ℝ)^2/r) ≤ condAvg J x (weight S) := by
  rw [←ColourLoad.cond_mul]
  apply expect_le_expect
  intro y _
  unfold weight
  apply mul_le_mul_of_nonneg_left _ (mark_nonneg _)
  apply tm
  have hz := Z_project (x := x) (y := pin J x y) h (fun i hi => by simp [pin,hi])
  gcongr

namespace Scale
variable {D A : ℝ} (s : Scale t r n D A) {P : Shield t r n}
  (hp : Controlled P (loss t r A)) {S J : Site n} (x : Labels (Fin n) t r)
include s hp

theorem weighted (ht : S.card = t) (h : J ⊆ S) (hk : 2 ≤ J.card)
    (hs : short t J.card) :
    condAvg J x (fun z => mark (localTest P S J z)) ≤
      two (-(r:ℝ)*edges t + (((J.card:ℝ)-2)*Real.logb 2 n + loss t r A +
      20*r*(J.card:ℝ)*bits t - 17/36*(Z x J:ℝ)^2/r)) := by
  by_cases ha : P.ok J x
  · have h₁ := weight_project h x
    have h₂ := hp.bound S J x ht h hk hs ha
    have h₃ : condAvg J x (fun z => mark (localTest P S J z)) ≤
        condAvg J x (fun z => mark (free z S ∧ regular z S)) :=
      ColourLoad.cond_mono (fun _ => mark_mono (fun hh => hh.1)) _
    apply h₃.trans
    apply (mul_le_mul_iff_left₀ (tp ((r:ℝ)*edges t + 17/36 * (Z x J:ℝ)^2/r))).mp
    apply (h₁.trans h₂).trans
    refine le_trans (mul_le_mul_of_nonneg_left (power_bits t (20*r*J.card))
      (mul_nonneg (pow_nonneg s.npos.le _) (tp _).le)) ?_
    conv_lhs =>
      lhs; lhs; lhs; rw [←log_id s.npos]
    rw [tpow,←ta,←ta,←ta,Nat.cast_sub hk]
    push_cast
    apply tm
    exact le_of_eq (by ring)
  · have hh : condAvg J x (fun z => mark (localTest P S J z)) = 0 := by
      rw [ColourLoad.cond_eq]
      apply expect_eq_zero
      intro y _
      exact mark_not (fun hq =>
        ha (hp.depends J (pin J x y) x (fun i hi => by simp [pin,hi]) (hq.2 hs)))
    rw [hh]
    exact (tp _).le

theorem meet (hb : RankBounds t D) (hr : 2 ≤ r) (ht : S.card = t) (h : J ⊆ S)
    (hk : 2 ≤ J.card) (hk' : J.card < t) :
    growth t n J.card * two (1 - edges t + cap t J.card) *
      condAvg J x (fun z => mark (localTest P S J z)) ≤ two (-8*(r:ℝ) - 10*bits t) := by
  have h₁ : condAvg J x (fun z => mark (localTest P S J z)) ≤
      condAvg J x (fun z => mark (free z S ∧ regular z S)) :=
    ColourLoad.cond_mono (fun _ => mark_mono (fun hh => hh.1)) _
  by_cases hs : short t J.card
  · let q := (t:ℝ)*(Z x J:ℝ) + D*r*((J.card:ℝ)^2+(bits t)^2)
    rcases le_or_gt (change t n J.card + cap t J.card + q) 0 with hm|hm
    · have h₂ : condAvg J x (fun z => mark (free z S ∧ regular z S)) ≤
          condAvg J x (fun z => mark (free z S)) :=
        ColourLoad.cond_mono (fun _ => mark_mono And.left) _
      have h₃ := hb.small r hr (Fin n) S J x ht h
      rw [add_assoc] at h₃
      apply s.unit hk hk'.le (h₁.trans (h₂.trans h₃))
      exact hm.trans (by linarith [s.paid,s.rp,s.left])
    exact s.unit hk hk'.le (s.weighted hp x ht h hk hs) (s.short_cost hr hk hs _ hm)
  · have h₂ := hb.large r hr (Fin n) S J x ht h
    rw [add_assoc] at h₂
    exact s.unit hk hk'.le (h₁.trans h₂) (s.large hk hk' hs)

end Scale

end Ramsey.Triangular
