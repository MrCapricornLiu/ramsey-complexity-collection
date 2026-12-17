module
public import Ramsey.Transversal.State

/-! # Paying for the next position -/
@[expose] public section
noncomputable section
open Finset Real
open scoped Classical
namespace Ramsey.Transversal

variable {I V : Type} [Fintype I] [Fintype V] {K : ℕ} {m κ η δ ρ U : ℝ}
variable {D : I → I → V → V → Prop} {w : I → V → ℝ} {W R : I → V → V → ℝ}
  {S : Finset I} {s : I → ℝ} {p : V → ℝ} {i : I}

omit [Fintype I] in
lemma flip_density (sym : ∀ i j x y, D i j x y ↔ D j i y x) (i j : I) :
    density (D j i) = density (D i j) := by
  rw [density,expect_comm]
  simp only [density,sym j i]

lemma unit_patch [DecidableEq I] (C : Control (Fintype.card V) (Fintype.card I) K m κ δ ρ U)
    (A : Stable D m κ ρ U S w s)
    (B : ∀ j ∈ S, κ ≤ mass (w j)) (hp : Dist K p)
    (fc : ∀ i j, i ≠ j → CanFill (D i j) K δ) (j : I) :
    ∃ W R, j ∈ S.erase i → Patch δ p (w j) (D i j) W R := by
  by_cases hj : j ∈ S.erase i
  · have ⟨hne,hs⟩ := mem_erase.mp hj
    have hw := A.box j hs
    have hu := (A.upper j hs).trans (add_le_add le_rfl (slack_le S C.tol.le))
    have ht : mass (w j) ≤ 2 := by linarith only [hu,C.le,C.drift]
    obtain ⟨X⟩ := fc i j hne.symm p _ hp (C.dist hw (B j hs))
    exact ⟨X.W,X.R,fun _ => X.patch (fun x => (hw x).1) (C.pos.trans_le (B j hs)) ht C.prec.le⟩
  exact ⟨0,0,fun h => (hj h).elim⟩

theorem one_step : StepGoal := by
  intro I V _ _ _ _ _ D K m κ η δ ρ U C sym fc P
  refine ⟨initial C,?_⟩
  intro S w s i hi A hs
  have H (j : I) (hj : j ∈ S) :
      entropy κ (w j) ≤ 1/m + s j + 3 * Fintype.card I * ρ :=
    (A.loss j hj).trans (by rw [mul_assoc]; gcongr; exact slack_le S C.tol.le)
  have M (j : I) (hj : j ∈ S) : P.F j ≤ mass (w j) :=
    C.safe_mass (P.lo j) (H j hj) (hs j hj) (A.box j hj)
  have hM (j : I) (hj : j ∈ S) := (P.lo j).trans (M j hj)
  have hi' := C.pos.trans_le (hM i hi)
  have hp := C.dist (A.box i hi) (hM i hi)
  choose W R hR using unit_patch (i := i) C A hM hp fc
  refine ⟨normalize (w i), nextWeight U w W, payment m w R,
    (fun x => ρ < variation D (S.erase i) w W x),hp,?_,
    active_step sym hi' hR,(fun j hj => (hR j hj).cost_range C.m_pos),?_,
    Variation.bound C hp (fun j hj => A.box j (mem_of_mem_erase hj)) hR,
    (fun _ hx => A.persist C hi hR (le_of_not_gt hx))⟩
  · exact C.safe_price (P.lo i) (P.hi i) (H i hi) (hs i hi)
      ((A.upper i hi).trans (add_le_add le_rfl (slack_le S C.tol.le))) (A.box i hi)
  intro j hj
  have ⟨hne,h⟩ := mem_erase.mp hj
  rw [charges,ite_eq_right hne,flip_density sym]
  refine (hR j hj).charge_bound hp C ?_ (P.lo i) (M i hi)
    ((A.mixed i hi j h hne.symm).trans (add_le_add le_rfl (slack_le S C.tol.le)))
  exact expect_nonneg fun _ _ => expect_nonneg fun _ _ => (flag_box _).1

end Ramsey.Transversal
