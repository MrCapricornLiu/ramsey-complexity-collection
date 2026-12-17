module
public import Ramsey.Mass.Funds

@[expose] public section

/-! # One step of the deterministic selection

The multiplier on the sum of the excesses decreases by one unit of
4 B² K. It pays for the possible correlations with the next row.
-/

noncomputable section
open scoped Classical BigOperators
open Finset
namespace Ramsey.Mass

def error (k B K δ : ℝ) : ℝ :=
  k * (4*B^3*K*δ) + 4*B^2*K*k * (k^2*(2*B^2*δ))

namespace Plan

variable {I V : Type} [Fintype I] [Fintype V] {D : I → I → V → V → Prop}
    {B K δ : ℝ} {A : Table D δ} {S : Finset I} {i : I} {w : I → V → ℝ}
    (P : Plan A K)

def primary (B : ℝ) (S : Finset I) (w : I → V → ℝ) : ℝ :=
  ∑ j ∈ S, cost B (w j) (P.fund S j)

def score (B : ℝ) (S : Finset I) (w : I → V → ℝ) : ℝ :=
  P.primary B S w + 4*B^2*K*S.card * total A w

theorem has_mass (hB : 0 < B) (hK : 1 ≤ K) (hs : P.score B S w < B/4) (hi : i ∈ S) :
    1/2 ≤ 𝔼 x, w i x := by
  have hlo (j : I) : B * missed (w j) ≤ cost B (w j) (P.fund S j) :=
    cost_ge fun y => (P.range hK S j y).1
  have h₁ : B * missed (w i) ≤ P.primary B S w :=
    le_trans (hlo i) (single_le_sum (f:=fun j => cost B (w j) (P.fund S j))
      (fun j _ => (mul_nonneg hB.le (missed_nn _)).trans (hlo j)) hi)
  have h₂ : P.primary B S w ≤ P.score B S w :=
    le_add_of_nonneg_right (mul_nonneg (by have := zero_le_one.trans hK; positivity) (total_nn _ _))
  have h₃ : missed (w i) < 1/4 :=
    lt_of_mul_lt_mul_left ((h₁.trans h₂).trans_lt (hs.trans_eq (by ring))) hB.le
  exact le_of_not_gt (fun h => by
    have hh := (le_max_left _ _).trans_lt h₃
    linarith)

theorem av_primary (hB : 0 ≤ B) (hK : 1 ≤ K) (hd : 0 ≤ δ)
    (hw : P.Valid B w) (hi : i ∈ S) (he : ∀ j ∈ S.erase i, P.before i j)
    (a : Draw (w i)) :
    av a (fun x => P.primary B (S.erase i) (next A B (S.erase i) w i x)) ≤
    P.primary B S w + (Fintype.card I:ℝ)*(4*B^3*K*δ) + 4*B^2*K * total A w := by
  let T := S.erase i
  have hh (j : I) (hj : j ∈ T) :
      av a (fun x => cost B (next A B T w i x j) (P.fund T j)) ≤
        cost B (w j) (P.fund S j) + 4*B^3*K*δ + 4*B^2*K * offset (w i) (A i j) := by
    simp only [next,ite_eq_left hj]
    exact av_cost a hB hK hd (hw.1 i) (hw.1 j) (P.range hK T j) _
      (fun y hy => P.pays hi (he j hj) _ (hw.2 j y hy))
  have h := sum_le_sum hh
  rw [sum_add_distrib,sum_add_distrib,sum_const,nsmul_eq_mul,← mul_sum] at h
  unfold primary
  rw [av_sum]
  refine h.trans (add_le_add (add_le_add ?_ ?_) ?_)
  · exact sum_le_sum_of_subset_of_nonneg (erase_subset i S)
      fun j _ _ => (mul_nonneg hB (missed_nn _)).trans (cost_ge fun y => (P.range hK S j y).1)
  · exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (card_le_univ T))
      (by have := zero_le_one.trans hK; positivity)
  · exact mul_le_mul_of_nonneg_left (total_row A w i T)
      (by have := zero_le_one.trans hK; positivity)

theorem av_score [Nonempty V] (hB : 0 ≤ B) (hK : 1 ≤ K) (hd : 0 ≤ δ)
    (hw : P.Valid B w) (hi : i ∈ S) (he : ∀ j ∈ S.erase i, P.before i j)
    (a : Draw (w i)) :
    av a (fun x => P.score B (S.erase i) (next A B (S.erase i) w i x)) ≤
    P.score B S w + error (Fintype.card I) B K δ := by
  let T := S.erase i
  have hp := P.av_primary hB hK hd hw hi he a
  have hk : 0 ≤ K := zero_le_one.trans hK
  have hv := mul_le_mul_of_nonneg_left (av_total a hB hd hw.1 A T)
    (by positivity : 0 ≤ 4*B^2*K*T.card)
  have h₁ : (S.card:ℝ) = T.card + 1 := by exact_mod_cast (card_erase_add_one hi).symm
  have h₂ := mul_le_mul_of_nonneg_right
    (Nat.cast_le.mpr (card_le_univ T) : (T.card:ℝ) ≤ Fintype.card I)
    (by positivity : 0 ≤ 4*B^2*K*((Fintype.card I:ℝ)^2*(2*B^2*δ)))
  rw [score,h₁]
  simp only [score,av_add,av_mul,error]
  change _ ≤ primary P B S w + _ + _
  linarith only [hp,hv,h₂]

end Plan
end Ramsey.Mass
