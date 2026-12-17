module
public import Ramsey.CorePartition.GroupFour

/-! # The two induced-cost tests share a centring probability -/

@[expose] public section
noncomputable section
open scoped Classical BigOperators
open Finset
namespace Ramsey.CorePartition

open CoreCost CoreLocal

variable {I G : Type} {D F : I → I → ℝ} {g : I → G} {R : G → G → ℝ} {ω : ℝ}

theorem plan_range (hd : Kernel D) (hu : ∀ i j, D i j ≤ 1) (i j : I) :
    0 ≤ plan D i j ∧ plan D i j ≤ 1 := by
  obtain ⟨h,h',_⟩ := balance _ (hd.lo i j) (hu i j)
  exact ⟨h,h'.trans (by norm_num)⟩

theorem price_range (hd : Kernel D) (hu : ∀ i j, D i j ≤ 1)
    (hf : Kernel F) (hv : ∀ i j, F i j ≤ 1) (i j : I) :
    0 ≤ price D F i j ∧ price D F i j ≤ 1 := by
  have h : 0 ≤ 1 - F i j := sub_nonneg.mpr (hv i j)
  exact ⟨mul_nonneg h (hd.lo _ _),
    (mul_le_of_le_one_left (hd.lo _ _) (sub_le_self _ (hf.lo _ _))).trans (hu _ _)⟩

theorem reserve_symm (hd : Kernel D) (hf : Kernel F) (i j : I) :
    (F - plan D) i j = (F - plan D) j i := by
  simp only [Pi.sub_apply,plan,hf.symm i j,hd.symm i j]

theorem price_symm (hd : Kernel D) (hf : Kernel F) (i j : I) :
    (price D F - plan D) i j = (price D F - plan D) j i := by
  simp only [Pi.sub_apply,plan,price,hf.symm i j,hd.symm i j]

variable [Fintype I]

structure LawData (D : I → I → ℝ) (g : I → G) (R : G → G → ℝ) (ω : ℝ) : Prop where
  model : Kernel D
  bound : ∀ i j, D i j ≤ 1
  table : Block R
  agree : ∀ i j, g i ≠ g j → R (g i) (g j) = D i j
  small : ∀ i, (𝔼 j, flag (g i = g j)) ≤ ω

variable [Nonempty I] [Fintype G]

theorem centered (h : LawData D g R ω) (f : I → I → ℝ → ℝ)
    (hb : ∀ z i j, |f i j (reserved g (drawn z) i j)| ≤ 1)
    (hc : ∀ i j, coinValue D i j (f i j) = 0) :
    independent (coin R)
      (fun z => c4 (fun i j => f i j (reserved g (drawn z) i j))) ≤ 12 * ω := by
  have h' := grouped_estimate (coin_law h.table) h.small
    (fun z => cycle (fun i j => f i j (reserved g (drawn z) i j))) (fun _ _ _ _ => 0)
    (fun z i j l r => abs_cycle (hb z _ _) (hb z _ _) (hb z _ _) (hb z _ _))
    (fun _ _ _ _ => by norm_num) (fun i j l r hd => by
      unfold cycle
      rw [diagonal_free h.table h.agree hd (f i j) (f j l) (f l r) (f r i),hc]
      simp)
  simpa only [c4,Fintype.expect_const,zero_add] using h'

theorem reserve_four (h : LawData D g R ω) :
    independent (coin R)
      (fun z => c4 (reserved g (drawn z) - plan D)) ≤ 12 * ω := by
  refine centered h (fun i j b => b - plan D i j) ?_ ?_
  · intro z i j
    obtain ⟨hl,hu⟩ := plan_range h.model h.bound i j
    exact unit_gap ((reserved_kernel _ _).lo _ _) (reserved_bound _ _ _ _) hl hu
  intro i j
  unfold coinValue plan
  ring

theorem price_four (h : LawData D g R ω) :
    independent (coin R)
      (fun z => c4 (price D (reserved g (drawn z)) - plan D)) ≤ 12 * ω := by
  refine centered h (fun i j b => (1-b) * D i j - plan D i j) ?_ ?_
  · intro z i j
    obtain ⟨hl,hu⟩ := plan_range h.model h.bound i j
    obtain ⟨hf,hf'⟩ := price_range h.model h.bound (reserved_kernel g z)
      (reserved_bound _ _) i j
    exact unit_gap hf hf' hl hu
  intro i j
  have he := (balance _ (h.model.lo i j) (h.bound i j)).2.2.1
  unfold coinValue plan
  linarith only [he]

end Ramsey.CorePartition
