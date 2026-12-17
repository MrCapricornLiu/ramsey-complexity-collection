module
public import Ramsey.Expansion.Lift

/-! # The dynamic polynomial calculus bound on the restricted board -/

@[expose] public section
noncomputable section
open Function Finset Filter
open scoped Classical BigOperators
open Ramsey.ExpansionGraph (neigh unique Expand)

namespace Ramsey.Expansion

open MvPolynomial

variable {P H F : Type} [Field F] {D : ℕ}

theorem pc_degree {τ : Type} {A : Set (MvPolynomial τ F)}
    {p : MvPolynomial τ F} (h : PC A D p) : p.totalDegree ≤ D := by
  induction h with
  | input _ hd | boolean _ hd | times _ _ hd _ => exact hd
  | linear c d _ _ h₁ h₂ =>
    exact (totalDegree_add _ _).trans (max_le
      ((totalDegree_smul_le c _).trans h₁) ((totalDegree_smul_le d _).trans h₂))

variable [Fintype P] [Fintype H] {R a t : ℕ} {σ : Vert a → Fin 16}
  {E : P → Fin 16 → H} {p : MvPolynomial (P × Fin a) F}

theorem board_input (hR : 40 ≤ R) (he : Expand E R) (W : Weights σ (rm F t))
    (hp : p ∈ boardInputs E σ F) : W.killed E R (peval p) := by
  obtain ⟨i,j,hij,u,v,hcol,rfl⟩ := hp
  apply W.killed_pair E hR he hij
  · refine mem_box.mpr fun k hk x => ?_
    have hi : i ≠ k := fun e => hk (by simp [e])
    have hj : j ≠ k := fun e => hk (by simp [e])
    simp only [peval_forbid, update_of_ne hi, update_of_ne hj]
    exact rm_const _ _ _
  · intro x hn
    rw [peval_forbid]
    exact ite_eq_right (fun h => hn (by rw [h.1,h.2,hcol]))

theorem board_invariant (hR : 40 ≤ R) (he : Expand E R) (W : Weights σ (rm F t))
    (hd : D < (R/512) * (t+1)) (h : PC (boardInputs E σ F) D p) :
    W.killed E R (peval p) := by
  induction h with
  | input ha _ => exact board_input hR he W ha
  | boolean z _ =>
    have hz : peval ((X z : MvPolynomial (P × Fin a) F)^2 - X z) = 0 := by
      funext x
      simp only [peval, map_sub, map_pow, eval_X]
      split <;> simp
    rw [hz]
    exact W.killed_zero E
  | @linear p q c d _ _ h₁ h₂ =>
    have hlin : peval (c • p + d • q) = c • peval p + d • peval q := by
      funext x
      simp [peval,MvPolynomial.smul_eq_C_mul]
    rw [hlin]
    exact W.killed_linear E h₁ h₂ c d
  | @times p z hp _ ih =>
    have hgate : peval (X z * p) =
        gate z.1 (fun x : Vert a => if x z.2 then (1:F) else 0) (peval p) := by
      funext x
      simp [peval,gate_apply]
    rw [hgate]
    exact W.killed_gate E hR he ih (peval_width ((pc_degree hp).trans_lt hd)) _ _

theorem board : BoardGoal := by
  intro P H _ _ E R hR he a σ F _ hr D hp
  by_contra! hd
  obtain ⟨W⟩ := weights_exist hr
  have hk := board_invariant hR he W hd hp
  have h1 : peval (1 : MvPolynomial (P × Fin a) F) = 1 := by
    funext x
    simp [peval]
  rw [h1] at hk
  exact W.not_killed_one E he (rm_const F _ 1) hk

end Ramsey.Expansion
