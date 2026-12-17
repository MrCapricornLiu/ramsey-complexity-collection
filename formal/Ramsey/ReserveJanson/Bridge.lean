module
public import Ramsey.ReserveJanson.BridgeGoal

/-! # Compatibility of the cylinder and record conventions -/

@[expose] public section
noncomputable section
open Finset
open scoped Classical BigOperators
namespace Ramsey.ReserveJanson

theorem projection_id : CylinderGoal := by
  intro I V _ _ w U x
  apply sum_congr rfl
  intro y _
  simp only [id_eq]
  rw [show (∀ i ∈ U, x i = y i) = (∀ i ∈ U, y i = x i) from
    propext ⟨fun h i hi => (h i hi).symm, fun h i hi => (h i hi).symm⟩]

theorem mass_add_flip {I : Type} (W : I → I → ℝ) (U : Finset I) :
    CoreCost.mass (fun i j => W i j + W j i) U = ∑ i ∈ U, ∑ j ∈ U, W i j := by
  unfold CoreCost.mass
  simp only [sum_add_distrib]
  rw [sum_comm (s := U) (t := U) (f := fun i j => W j i)]
  ring

theorem edges_mass : MassGoal := by
  intro k G g E hd hs U
  let F := CorePartition.retained g E
  let W : Fin k → Fin k → ℝ := fun i j => flag ((i, j) ∈ F)
  have h : CorePartition.reserved g E = fun i j => W i j + W j i := by
    funext i j
    rcases lt_trichotomy i j with hij|hij|hij
    · simp [CorePartition.reserved, W, F, CorePartition.retained, hij, not_lt_of_ge hij.le, flag]
    · subst j
      simp [CorePartition.reserved, W, F, CorePartition.retained, hd, flag]
    · simp [CorePartition.reserved, W, F, CorePartition.retained, hij, not_lt_of_ge hij.le,
        hs (g i) (g j), flag]
  rw [h, mass_add_flip, ← sum_product' U U W]
  change (edges F U : ℝ) = ∑ p ∈ U ×ˢ U, flag ((p.1, p.2) ∈ F)
  simp only [Prod.mk.eta, flag, sum_boole, edges]
  congr 2
  ext p
  simp [and_comm]

theorem pow_edges : PowEdgesGoal := by
  intro k G g E hd hs U
  rw [← edges_mass (g := g) hd hs U, Real.rpow_natCast]

theorem pow_choose : ChooseGoal := by
  intro n
  rw [← Nat.cast_choose_two ℝ, Real.rpow_natCast]

theorem normalize : NormalizeGoal := by
  intro I V _ _ q W B w Z p Good hD hw hp h
  let v := fun x => w x * flag (Good x)
  let t := ∑ x, v x
  have hpt : p ≤ t := h
  have ht : 0 < t := hp.trans_le hpt
  have hv (x) : 0 ≤ v x := by
    by_cases hx : Good x
    · simpa [v, flag, hx] using hw x
    · simp [v, flag, hx]
  have supp (x) (hx : v x / t ≠ 0) : w x ≠ 0 ∧ Good x := by
    constructor
    · intro hx'
      simp [v, hx'] at hx
    · by_contra hn
      simp [v, flag, hn] at hx
  refine ⟨fun x => v x / t, ⟨fun x => div_nonneg (hv x) ht.le, ?_⟩, supp,
    ⟨hD.init, hD.mult, div_nonneg hD.coeff hp.le, fun x hx => hD.ok x (supp x hx).1, ?_⟩⟩
  · rw [← sum_div]
    exact div_self ht.ne'
  · intro x hx
    rw [div_mul_eq_mul_div, div_mul_eq_mul_div]
    apply (div_le_div_of_nonneg_left (hv x) hp hpt).trans
    apply div_le_div_of_nonneg_right _ hp.le
    simpa only [v, flag, ite_eq_left (supp x hx).2, mul_one] using hD.density x (supp x hx).1

end Ramsey.ReserveJanson
