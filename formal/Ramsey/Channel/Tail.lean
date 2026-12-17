module
public import Ramsey.Channel.Distance

/-! # Gaussian upper tail below one-half block error -/

@[expose] public section
noncomputable section
open scoped Classical BigOperators
open Finset Function Module Submodule
namespace Ramsey.Channel
open Threshold

open Real
variable {I : Type} [Fintype I] {C : Code I} {D e : ℝ}

theorem Distance.tail (h : Distance C D) (hd : 0 ≤ D) (he : 0 < e) (he' : e ≤ 1/8)
    (hs : prob (1/2 + e) (block C) ≤ 1/2) :
    prob (1/2) (block C) ≤ exp (-D * e^2 / 36) := by
  let P := fun q => prob q (block C)
  let Q := fun q => slope (fun x => bit (block C x)) q
  let G := fun q => √(-log (P q))
  let R := fun q => -(Q q / P q) / (2 * G q)
  let b := 1/2 + e
  have hb : 1/2 < b := by unfold b; linarith
  have hb' : b < 1 := by unfold b; linarith
  by_cases ha : P (1/2) ≤ 0
  · exact ha.trans (exp_pos _).le
  have mp : MonotoneOn P (Set.Icc 0 1) := prob_monotone _ (level_mono _ 1)
  have bounds {q} (hq : q ∈ Set.Icc (1/2) b) : 0 < P q ∧ P q ≤ 1/2 := by
    have h₀ : q ∈ Set.Icc (0:ℝ) 1 := ⟨by linarith [hq.1],hq.2.trans hb'.le⟩
    exact ⟨lt_of_lt_of_le (lt_of_not_ge ha) (mp (by constructor <;> norm_num) h₀ hq.1),
      (mp h₀ ⟨by linarith,hb'.le⟩ hq.2).trans hs⟩
  have pos {q} (hq : q ∈ Set.Icc (1/2) b) : 0 < -log (P q) :=
    neg_pos.mpr (log_neg (bounds hq).1 (lt_of_le_of_lt (bounds hq).2 (by norm_num)))
  have deriv (q) (hq : q ∈ Set.Icc (1/2) b) : HasDerivAt G (R q) q := by
    have hp : HasDerivAt P (Q q) q := russo _ _
    exact (hp.log (bounds hq).1.ne').neg.sqrt (pos hq).ne'
  obtain ⟨x,hx,hx'⟩ := exists_hasDerivAt_eq_slope G R hb
    (fun q hq => (deriv q hq).continuousAt.continuousWithinAt)
    (fun q hq => deriv q (Set.Ioo_subset_Icc_self hq))
  have hc := Set.Ioo_subset_Icc_self hx
  have h₁ : 0 < G x := Real.sqrt_pos.mpr (pos hc)
  have h₂ : 1/3 * √D * P x * G x ≤ Q x :=
    block_rate h hd hx.1.le (hx.2.trans hb') (bounds hc).2
  have h₃ : R x ≤ -√D / 6 := by
    dsimp only [R]
    have := (bounds hc).1
    field_simp
    linarith
  rw [hx',div_le_iff₀ (sub_pos.mpr hb),show b-1/2 = e by dsimp [b]; ring] at h₃
  have h₄ : √D * e / 6 ≤ G (1/2) := by
    linarith [show 0 ≤ G b from sqrt_nonneg _]
  have h₅ := pow_le_pow_left₀ (by positivity) h₄ 2
  rw [show G (1/2) ^ 2 = -log (P (1/2)) from sq_sqrt
    (pos (show (1:ℝ)/2 ∈ Set.Icc _ b from ⟨le_rfl,hb.le⟩)).le,
    div_pow,mul_pow,sq_sqrt hd] at h₅
  exact (Real.log_le_iff_le_exp (lt_of_not_ge ha)).mp (by linarith)

end Ramsey.Channel
