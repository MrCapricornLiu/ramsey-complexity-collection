module
public import Ramsey.CorePartition.MatrixFour

/-! # Direct averaging of the unreserved residual on selected labels -/

@[expose] public section
noncomputable section
open scoped Classical BigOperators
open Finset
namespace Ramsey.CorePartition

open CoreCost CoreLocal

variable {I V G : Type} {A B : Table I V} {D F : I → I → ℝ}

theorem rest_symm (ha : Template A) (hd : Kernel D) (hf : Kernel F)
    (i j : I) (u v : V) : rest A D F i j u v = rest A D F j i v u := by
  rw [rest,rest,hf.symm i j,hd.symm i j,ha.symm i j u v]

theorem rest_bound (ha : Template A) (hd : Kernel D) (hu : ∀ i j, D i j ≤ 1)
    (hf : Kernel F) (hv : ∀ i j, F i j ≤ 1) (i j : I) (u v : V) :
    |rest A D F i j u v| ≤ 1 := by
  rw [rest,abs_mul,abs_of_nonneg (sub_nonneg.mpr (hv i j))]
  exact (mul_le_of_le_one_left (abs_nonneg _) (sub_le_self _ (hf.lo _ _))).trans
    (unit_gap (ha.lo _ _ _ _) (ha.hi _ _ _ _) (hd.lo _ _) (hu _ _))

def entry (A : Table I V) (D : I → I → ℝ) (i j : I) (u v : V) (b : ℝ) : ℝ :=
  (1-b) * (A i j u v - D i j)

theorem entry_mean (A : Table I V) (D : I → I → ℝ) (i j : I) (u v : V) :
    coinValue D i j (entry A D i j u v) = rest A D (plan D) i j u v := by
  simp [coinValue,entry,rest,plan]

variable [Fintype I] [Fintype V] [Fintype G] {p : I → V → ℝ} {R : G → G → ℝ}
  {g : I → G} {ω : ℝ}

theorem rest_lift (h : LawData D g R ω)
    (he : ∀ i j, g i ≠ g j → ∀ u v, p i u ≠ 0 → p j v ≠ 0 →
      B i j u v = rest A D (plan D) i j u v)
    {i j l r : I} (hd : Distinct4 (g i) (g j) (g l) (g r)) :
    independent (coin R) (fun z => lifted p (rest A D (reserved g (drawn z))) i j l r) =
      lifted p B i j l r := by
  simp only [lifted,mul_sum,independent_fin]
  refine sum_congr rfl fun a _ => sum_congr rfl fun b _ =>
    sum_congr rfl fun c _ => sum_congr rfl fun d _ => ?_
  simp only [independent_mul]
  by_cases hi : p i a = 0
  · simp [hi]
  by_cases hj : p j b = 0
  · simp [hj]
  by_cases hl : p l c = 0
  · simp [hl]
  by_cases hr : p r d = 0
  · simp [hr]
  have hh := diagonal_free h.table h.agree hd (entry A D i j a b) (entry A D j l b c)
    (entry A D l r c d) (entry A D r i d a)
  simp only [entry_mean] at hh
  obtain ⟨hij,_,hir,hjl,_,hlr⟩ := hd
  rw [he i j hij a b hi hj,he j l hjl b c hj hl,he l r hlr c d hl hr,
    he r i hir.symm d a hr hi]
  exact congrArg (fun x => p i a * (p j b * (p l c * (p r d * x)))) hh

theorem rest_four [Nonempty I] (hp : ProductLaw p) (ha : Template A) (h : LawData D g R ω)
    (hb : ∀ i j u v, |B i j u v| ≤ 1)
    (he : ∀ i j, g i ≠ g j → ∀ u v, p i u ≠ 0 → p j v ≠ 0 →
      B i j u v = rest A D (plan D) i j u v) :
    independent (coin R) (fun z => mixedC4 p (rest A D (reserved g (drawn z)))) ≤
      mixedC4 p B + 12*ω :=
  grouped_estimate (coin_law h.table) h.small
    (fun z => lifted p (rest A D (reserved g (drawn z)))) (lifted p B)
    (fun z => abs_lifted hp
      (rest_bound ha h.model h.bound (reserved_kernel g z) (reserved_bound _ _)))
    (abs_lifted hp hb) (fun _ _ _ _ => rest_lift h he)

end Ramsey.CorePartition
