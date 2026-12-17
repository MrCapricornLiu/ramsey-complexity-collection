module
public import Ramsey.Channel.Levels
public import Ramsey.Channel.Speed

/-! # Transferring bit recovery to block recovery by a log potential -/

@[expose] public section
noncomputable section
open scoped Classical BigOperators
open Finset Function Module Submodule
namespace Ramsey.Channel
open Threshold

open Real
variable {I : Type} [Fintype I] {C : Code I} {κ e J d : ℝ}

theorem Growth.median (h : Growth C J d) (hj : 0 < J) (hd : 0 < d)
    (he : 0 < e) (he' : e ≤ 1/8)
    (hs : 4 * avg (1/2 + 2*e) (amount C) ≤ J)
    (hd' : 8 * log (Fintype.card I + 1) ≤ e*d) :
    prob (1/2 + e) (block C) ≤ 1/2 := by
  let a := (1:ℝ)/2 + e
  let b := (1:ℝ)/2 + 2*e
  have ha : 0 < a := by dsimp [a]; linarith
  have hb : b < 1 := by dsimp [b]; linarith
  have hab : a < b := by dsimp [a,b]; linarith
  have pa : a ∈ Set.Icc (0:ℝ) 1 := ⟨ha.le,(hab.trans hb).le⟩
  have pb : b ∈ Set.Icc (0:ℝ) 1 := ⟨(ha.trans hab).le,hb.le⟩
  obtain ⟨x,hx,heq⟩ := exists_hasDerivAt_eq_slope (fun p => avg p (ψ C))
    (slope (ψ C)) hab (fun p _ => (russo _ p).continuousAt.continuousWithinAt)
    (fun p _ => russo _ p)
  have px : x ∈ Set.Icc (0:ℝ) 1 := ⟨(ha.trans hx.1).le,(hx.2.trans hb).le⟩
  have h₁ := (prob_monotone (block C) (level_mono C 1)) pa px hx.1.le
  have h₂ : J⁻¹ * avg x (amount C) ≤ 1/4 := by
    have := avg_monotone _ (amount_mono C) px pb hx.2.le
    apply (inv_mul_le_iff₀ hj).mpr
    change 4 * avg b (amount C) ≤ J at hs
    linarith
  have h₃ := h.at_bias hj hd px
  have h₄ : slope (ψ C) x ≤ d/8 := by
    rw [heq,div_le_iff₀ (sub_pos.mpr hab),show b-a = e by dsimp [a,b]; ring]
    linarith [(ψ_bounds C pa).1,(ψ_bounds C pb).2]
  change prob a (block C) ≤ _
  nlinarith

variable [DecidableEq I]

structure Ready (C : Code I) (e κ J d : ℝ) : Prop where
  moves : Moves C
  many : Many C (κ * exp κ)
  room : (finrank K C : ℝ) / Fintype.card I ≤ 1/2 - 4*e
  growth : Growth C J d
  small : 4 * Fintype.card I * exp (-κ * e / 2) ≤ J
  large : 8 * log (Fintype.card I + 1) ≤ e*d
  bias_pos : 0 < e
  bias_le : e ≤ 1/8
  exponent : 0 < κ
  margin : 4 ≤ κ * e
  cutoff : 0 < J
  scale : 0 < d

theorem Ready.median (h : Ready C e κ J d) (i : I) :
    prob (1/2 + e) (block C) ≤ 1/2 := by
  apply h.growth.median h.cutoff h.scale h.bias_pos h.bias_le _ h.large
  let p := (1:ℝ)/2 + 2*e
  have hp : p ∈ Set.Icc (0:ℝ) 1 :=
    ⟨by unfold p; linarith [h.bias_pos], by unfold p; linarith [h.bias_le]⟩
  have hs : avg p (amount C) ≤ (Fintype.card I : ℝ) * exit C i p := by
    calc
      _ ≤ avg p (fun x => ((supp (short C x)).card : ℝ)) :=
        ordered hp fun x => Nat.cast_le.mpr (support_bound _)
      _ = p * ∑ j, prob p (extrinsic C j) := mean_support _ _
      _ ≤ _ := by
        rw [h.moves.sum i]
        exact mul_le_of_le_one_left (mul_nonneg (Nat.cast_nonneg _) (exit_mem C i hp).1) hp.2
  apply le_trans _ h.small
  rw [mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  exact hs.trans (mul_le_mul_of_nonneg_left
    (Ramsey.Channel.small i h.exponent h.many h.moves h.bias_pos h.bias_le h.margin h.room)
    (Nat.cast_nonneg _))

end Ramsey.Channel
