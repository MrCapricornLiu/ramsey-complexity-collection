module
public import Ramsey.CorePartition.Calculus
public import Ramsey.CorePartition.Averages

/-! # Cost of the typed matrix after deleting its diagonal -/

@[expose] public section
noncomputable section
open scoped Classical BigOperators
open Finset
namespace Ramsey.CorePartition

open CoreCost CoreLocal

variable {I V C : Type} {A : Table I V} {J : C → C → ℝ}

structure Block (J : C → C → ℝ) : Prop where
  symm : ∀ a b, J a b = J b a
  lo : ∀ a b, 0 ≤ J a b
  hi : ∀ a b, J a b ≤ 1

def blockTable (c : I × V → C) (J : C → C → ℝ) : Table I V :=
  fun i j u v => J (c (i,u)) (c (j,v))

theorem typed_kernel (hJ : Block J) (c : I × V → C) (r : I → V) :
    Kernel (typed c r J) := by
  refine ⟨fun i => by simp [typed],fun i j => ?_,fun i j => ?_⟩
  · by_cases h : i = j
    · subst j
      rfl
    simp only [typed,ite_eq_right h,ite_eq_right (Ne.symm h)]
    apply hJ.symm
  unfold typed
  split_ifs
  · exact le_rfl
  apply hJ.lo

theorem typed_bound (hJ : Block J) (c : I × V → C) (r : I → V) (i j : I) :
    typed c r J i j ≤ 1 := by
  unfold typed
  split_ifs
  · exact zero_le_one
  apply hJ.hi

theorem typed_nonneg [Fintype I] (hJ : Block J) (c : I × V → C) (r : I → V) :
    0 ≤ mass (typed c r J) univ :=
  div_nonneg (sum_nonneg fun _ _ => sum_nonneg fun _ _ => (typed_kernel hJ c r).lo _ _)
    (by norm_num)

variable [Fintype I] [Fintype V] {p : I → V → ℝ}

theorem block_model (hp : ProductLaw p) (ha : Template A) (c : I × V → C) :
    Block (CorePartition.density (mixedWeight p) (mixedKernel A) c) := by
  have h₀ : ∀ x y, 0 ≤ mixedKernel A x y := fun _ _ => ha.lo _ _ _ _
  have h₁ : ∀ x y, mixedKernel A x y ≤ 1 := fun _ _ => ha.hi _ _ _ _
  have h := density_bounds (mixed_nonneg hp) h₀ h₁ c
  exact ⟨density_symm _ (fun _ _ => ha.symm _ _ _ _) c,fun i j => (h i j).1,fun i j => (h i j).2⟩

theorem typed_mean (hp : ProductLaw p) (hJ : Block J) (c : I × V → C) :
    independent p (fun r => mass (typed c r J) univ) ≤ inputCost p (blockTable c J) := by
  simp only [mass,independent_div,independent_fin,inputCost]
  refine div_le_div_of_nonneg_right (sum_le_sum fun i _ => sum_le_sum fun j _ => ?_)
    (by norm_num)
  by_cases hij : i = j
  · simp only [typed,ite_eq_left hij,hp.const]
    exact sum_nonneg fun u _ => sum_nonneg fun v _ =>
      mul_nonneg (mul_nonneg (hp.nonneg _ _) (hp.nonneg _ _)) (hJ.lo _ _)
  simp only [typed,ite_eq_right hij,blockTable]
  rw [two_coordinates hp hij (fun u v => J (c (i,u)) (c (j,v)))]
  simp only [mul_sum,mul_assoc,le_refl]

variable [Nonempty I]

theorem scaled_input (p : I → V → ℝ) (A : Table I V) :
    inputCost p A = rectangle (mixedWeight p) (mixedKernel A) univ univ *
      (Fintype.card I : ℝ)^2 / 2 := by
  have hk : (Fintype.card I : ℝ) ≠ 0 := by positivity
  unfold inputCost rectangle
  congr 1
  simp only [Fintype.sum_prod_type,mixedWeight,mixedKernel,sum_mul]
  refine sum_congr rfl fun i _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun u _ => sum_congr rfl fun j _ => sum_congr rfl fun v _ => ?_
  field_simp

theorem input_bound (hp : ProductLaw p) (ha : Template A) :
    inputCost p A ≤ (Fintype.card I : ℝ)^2 / 2 := by
  have hu : ∀ x y, mixedKernel A x y ≤ 1 := fun _ _ => ha.hi _ _ _ _
  have h := rect_mono (mixed_nonneg hp) hu univ univ
  rw [rect_const,mixed_total hp,one_mul,one_mul] at h
  rw [scaled_input]
  exact div_le_div_of_nonneg_right (mul_le_of_le_one_left (sq_nonneg _) h) (by norm_num)

theorem input_model [Fintype C] (hp : ProductLaw p) (ha : Template A) (c : I × V → C) :
    independent p (fun r => mass (typed c r
      (CorePartition.density (mixedWeight p) (mixedKernel A) c)) univ) ≤ inputCost p A := by
  refine (typed_mean hp (block_model hp ha c) c).trans_eq ?_
  rw [scaled_input,scaled_input p A]
  have h₀ : ∀ x y, 0 ≤ mixedKernel A x y := fun _ _ => ha.lo _ _ _ _
  have h₁ : ∀ x y, mixedKernel A x y ≤ 1 := fun _ _ => ha.hi _ _ _ _
  rw [← project_total (mixed_nonneg hp) h₀ h₁ c]
  rfl

end Ramsey.CorePartition
