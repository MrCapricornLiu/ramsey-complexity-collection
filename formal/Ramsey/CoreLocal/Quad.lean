module
public import Ramsey.CoreLocal.Signed
public import Ramsey.CoreLocal.CycleEdges

/-! # A pointwise estimate for all ordered quadruples of positions -/

@[expose] public section
noncomputable section
open Finset
open scoped Classical BigOperators
namespace Ramsey.CoreLocal

open CoreCost CoreFlow UniformMatrix

open CorePartition
variable {I V : Type} [Fintype I] [Fintype V] {W B U : Table I V}
  {H : I → I → ℝ} {p : I → V → ℝ} {k A η D κ : ℝ}

private theorem abs_four {a b c d : ℝ} (ha : |a| ≤ 1) (hb : |b| ≤ 1)
    (hc : |c| ≤ 1) (hd : |d| ≤ 1) : |a*b*c*d| ≤ 1 := by
  rw [abs_mul, abs_mul, abs_mul]
  exact (mul_le_of_le_one_right (by positivity) hd).trans
    ((mul_le_of_le_one_right (by positivity) hc).trans
      ((mul_le_of_le_one_right (by positivity) hb).trans ha))

omit [Fintype I] in
theorem lifted_abs (hp : ProductLaw p) (hu : ∀ i j a b, |U i j a b| ≤ 1)
    (i j l r : I) : |lifted p U i j l r| ≤ 1 := by
  have sub (i : I) (f : V → ℝ) (hf : ∀ v, |f v| ≤ 1) : |∑ v, p i v * f v| ≤ 1 := by
    refine (abs_sum_le_sum_abs _ _).trans (le_trans ?_ (hp.mass i).le)
    refine sum_le_sum fun v _ => ?_
    rw [abs_mul, abs_of_nonneg (hp.nonneg i v)]
    exact mul_le_of_le_one_right (hp.nonneg i v) (hf v)
  unfold lifted
  refine sub _ _ fun a => sub _ _ fun b => sub _ _ fun c => sub _ _ fun d => ?_
  exact abs_four (hu _ _ _ _) (hu _ _ _ _) (hu _ _ _ _) (hu _ _ _ _)

omit [Fintype I] [Fintype V] in
theorem cycle_abs (hm : Marking W B H U) (i j l r : I) (z : I → V) :
    |cycle (sample B z - H) i j l r| ≤ 1 :=
  abs_four (hm.bounded _ _ _ _) (hm.bounded _ _ _ _) (hm.bounded _ _ _ _) (hm.bounded _ _ _ _)

omit [Fintype I] [Fintype V] in
theorem cycle_on (B : Table I V) (H : I → I → ℝ) (i j l r : I) :
    On {i,j,l,r} (fun z => cycle (sample B z - H) i j l r) := by
  intro z z' hz
  simp only [cycle, Pi.sub_apply, sample, hz i (by simp), hz j (by simp),
    hz l (by simp), hz r (by simp)]

variable [Nonempty I] {x : I → V} {w : (I → V) → ℝ}

theorem quadruple (hw : CoreFlow.Matrix W) (hm : Marking W B H U)
    (hk : 0 ≤ k) (ha : 1 ≤ A) (hη : 0 ≤ η) (hD : 0 ≤ D) (hc : CutAll W k η D)
    (hflow : Flow W k A univ x p w) (hmass : 1-κ ≤ ∑ z, w z) (i j l r : I) :
    observe w (fun z => cycle (sample B z - H) i j l r) ≤
      growth (Fintype.card I) A * (lifted p U i j l r + 1 +
        65536 * Fintype.card I * (η+D*k) + 2*flag (¬ Distinct4 i j l r)) - (1-κ) := by
  have hp (i) := hflow.atom i (mem_univ i)
  have he : 0 ≤ η+D*k := by positivity
  have hg := growth_ge (Fintype.card I) ha
  have hn : (1:ℝ) ≤ Fintype.card I := by exact_mod_cast (Fintype.card_pos (α := I))
  by_cases hd : Distinct4 i j l r
  · have hs := shift_bound hw hk ha hη hD hc hflow hmass (quad_card hd)
      (cycle_on B H i j l r) (cycle_abs hm i j l r)
    have ht := (abs_le.mp (cycle_replacement hw hm hc he hp hd)).2
    refine hs.trans (sub_le_sub ?_ le_rfl)
    refine mul_le_mul_of_nonneg_left ?_ (zero_le_one.trans hg)
    rw [flag, ite_eq_right (not_not.mpr hd)]
    linarith only [ht, mul_le_mul_of_nonneg_right hn he, he]
  · have ht : observe w (fun z => cycle (sample B z - H) i j l r) ≤ 1 :=
      (sum_le_sum fun z _ => mul_le_of_le_one_right (hflow.nonneg z)
        (abs_le.mp (cycle_abs hm i j l r z)).2).trans hflow.mass
    have hb := (abs_le.mp (lifted_abs (productLaw_of_dist hp) hm.residual i j l r)).1
    have hl : 1-κ ≤ 1 := hmass.trans hflow.mass
    rw [flag, ite_eq_left hd]
    have haux : 2 ≤ lifted p U i j l r + 1 + 65536 * Fintype.card I * (η+D*k) + 2 * 1 :=
      by linarith only [hb, mul_nonneg (by positivity : 0 ≤ 65536*(Fintype.card I:ℝ)) he]
    exact ht.trans (by linarith only [hl, mul_le_mul hg haux (by norm_num) (zero_le_one.trans hg)])

end Ramsey.CoreLocal
