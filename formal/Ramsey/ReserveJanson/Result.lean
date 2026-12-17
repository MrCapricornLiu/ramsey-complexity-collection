module
public import Ramsey.ReserveJanson.Janson
public import Ramsey.Union

/-! # Taking the union over fixed records on a common sample space -/

@[expose] public section
noncomputable section
open Finset Real Filter
open scoped Classical BigOperators
namespace Ramsey.ReserveJanson

/-- The witness distribution can be chosen separately for each record.
No conditional law of the input is used here. -/
theorem result : RecordsGoal := by
  intro R Ω B _ _ _ _ X _ A read D hD
  refine flag_union_bound _ (fun r ω => Eligible (A r) D ∧ Miss (A r) (read r ω))
    (fun _ h => h) ?_
  intro r
  by_cases h : Eligible (A r) D
  · obtain ⟨w, hw, he⟩ := h
    calc
      _ = 𝔼 g, flag (Miss (A r) g) := by
        refine Fintype.expect_equiv (read r) _ _ fun ω => ?_
        rw [and_iff_right (show Eligible (A r) D from ⟨w, hw, he⟩)]
      _ ≤ _ := janson _ _ (A r) w D hw hD he
  simp only [h, false_and, flag, ite_eq_right not_false, expect_const_zero]
  exact (exp_pos _).le

/-- A record family with an injective fixed-length binary encoding. -/
theorem coded {R Ω B : Type} [Fintype R] [Fintype Ω] [Fintype B] [DecidableEq B]
    (X : R → Type) [∀ r, Fintype (X r)] (A : ∀ r, X r → Finset B)
    (read : R → Ω ≃ (B → Bool)) {D : ℝ} (hD : 0 < D)
    {b : ℕ} (encode : R ↪ (Fin b → Bool)) :
    (𝔼 ω, flag (∃ r, Eligible (A r) D ∧ Miss (A r) (read r ω))) ≤
      (2 : ℝ) ^ b * exp (-1 / (2 * D)) := by
  have hc : Fintype.card R ≤ 2 ^ b := by
    simpa [Fintype.card_fun] using Fintype.card_le_of_injective encode encode.injective
  refine (result _ _ _ X A read D hD).trans (mul_le_mul_of_nonneg_right ?_ (exp_pos _).le)
  exact_mod_cast hc

theorem decay : DecayGoal := by
  intro b D hpos hD hb
  have hinv : Tendsto (fun m => (D m)⁻¹) atTop atTop :=
    (tendsto_nhdsWithin_iff.mpr ⟨hD, hpos⟩ : Tendsto D atTop (nhdsWithin 0 (Set.Ioi 0))).inv_tendsto_nhdsGT_zero
  have h := (hb.mul_const (log 2)).sub_const (1 / 2)
  have hlim := (tendsto_exp_atBot.comp (h.neg_mul_atTop (by norm_num) hinv))
  refine hlim.congr' ?_
  filter_upwards [hpos] with m hm
  simp only [Function.comp_apply]
  rw [show ((2 : ℝ) ^ b m) = exp ((b m : ℝ) * log 2) by
    rw [exp_nat_mul, exp_log (by norm_num)], ← exp_add]
  congr 1
  field_simp
  ring

end Ramsey.ReserveJanson
