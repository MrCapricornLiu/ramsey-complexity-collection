module
public import Ramsey.Triangular.Partial

/-! # Charging irregular sets and excess exposure, including the regular mass -/

@[expose] public section
noncomputable section
open scoped Classical BigOperators
open Function Finset Filter
namespace Ramsey.Triangular

open Guards
variable {t r n : ℕ}

def many (P : Shield t r n) (x : Labels (Fin n) t r) (S : Site n) : Prop :=
  (t:ℝ)^2/4 < ((pairs S ∩ P.expose x).card : ℝ)

def exceptional (P : Shield t r n) (x : Labels (Fin n) t r) (S : Site n) : Prop :=
  free x S ∧ Disjoint S (P.discard x) ∧ (¬ regular x S ∨ many P x S)

theorem cond_rare [Nonempty (Cell (t-1) 0)] {P : Shield t r n} {b : ℝ} (hp : Controlled P b)
    {S : Site n} (ht : S.card = t) (x : Labels (Fin n) t r) :
    condAvg S x (fun y => mark (exceptional P y S)) ≤
      mark (free x S ∧ ¬ regular x S) + weight S x * two (-(r:ℝ)*edges t-12*r*t) := by
  have hn : 0 ≤ weight S x := mul_nonneg (mark_nonneg _) (tp _).le
  have he (y : Labels (Fin n) t r) : ∀ i ∈ S, pin S x y i = x i :=
    fun i hi => by simp [pin,hi]
  by_cases hf : free x S
  · by_cases h : regular x S
    · apply le_add_of_nonneg_of_le (mark_nonneg _)
      apply le_trans _ ((hp.many S x ht h).trans ?_)
      · rw [ColourLoad.cond_eq,ColourLoad.cond_eq]
        refine expect_le_expect fun y _ => mark_mono fun a => ⟨a.2.1,a.2.2.resolve_left ?_⟩
        exact not_not.mpr (same_regular (fun i hi => (he y i hi).symm) h)
      · rw [weight,mark_of ⟨hf,h⟩,one_mul,←ta]
        apply tm
        linarith only [show 0 ≤ (17/36:ℝ) * (Z x S:ℝ)^2/r by positivity]
    · rw [mark_of ⟨hf,h⟩]
      apply le_add_of_le_of_nonneg _ (mul_nonneg hn (tp _).le)
      rw [ColourLoad.cond_eq]
      apply expect_le univ_nonempty
      intro y _
      unfold mark
      split <;> norm_num
  · have hh : condAvg S x (fun y => mark (exceptional P y S)) = 0 := by
      rw [ColourLoad.cond_eq]
      apply expect_eq_zero
      exact fun y _ => mark_not (fun h => hf (same_free (he y) h.1))
    rw [hh]
    exact add_nonneg (mark_nonneg _) (mul_nonneg hn (tp _).le)

namespace Scale
variable {D A : ℝ} (s : Scale t r n D A)
include s

theorem exception_cost :
    two (-(r:ℝ)*edges t-12*r*t) +
      two (D*r*(bits t)^2)*two (-(r:ℝ)*edges t-12*r*t) ≤
        two (-(r:ℝ)*edges t-10*r*t) := by
  have hd : D ≤ A := by
    have h := s.high
    have hh : margin D ≤ margin D ^ 2 := by nlinarith
    have hm : D ≤ margin D := by unfold margin; linarith [s.d]
    linarith [s.big]
  have hb : D*(bits t)^2 ≤ (t:ℝ) := by
    linarith only [mul_le_mul_of_nonneg_right hd (sq_nonneg (bits t)),s.late,s.hp]
  have hc := mul_le_mul_of_nonneg_left hb (Nat.cast_nonneg r : (0:ℝ) ≤ r)
  have he : (1:ℝ) ≤ (r:ℝ)*t := by nlinarith [s.rp,s.tr]
  rw [←ta]
  let u := -(r:ℝ)*edges t-11*r*t
  have he₁ : -(r:ℝ)*edges t-12*r*t ≤ u := by unfold u; linarith
  have he₂ : D*r*(bits t)^2+(-(r:ℝ)*edges t-12*r*t) ≤ u := by unfold u; linarith
  apply le_trans (add_le_add (tm he₁) (tm he₂))
  rw [← two_mul,←tone,←ta]
  apply tm
  unfold u
  linarith

theorem exception_avg {P : Shield t r n} {b : ℝ} (hp : Controlled P b)
    (hb : RankBounds t D) (hr : 2 ≤ r) (S : Site n) (ht : S.card = t) :
    (𝔼 x, mark (exceptional P x S)) ≤ two (-(r:ℝ)*edges t - 10*r*t) := by
  have := cells_nonempty (t-1) 0 (by have := s.tt; omega)
  rw [ColourLoad.avg_cond S]
  refine (expect_le_expect (fun x _ => cond_rare hp ht x)).trans ?_
  rw [expect_add_distrib,←expect_mul]
  exact (add_le_add (hb.tail r hr (Fin n) S ht)
      (mul_le_mul_of_nonneg_right (hb.mass r hr (Fin n) S ht) (tp _).le)).trans s.exception_cost

end Scale

end Ramsey.Triangular
