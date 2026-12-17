module
public import Ramsey.CorePartition.Selection
public import Ramsey.CorePartition.Grouping
public import Ramsey.CorePartition.Representatives

/-! # From selected representatives to grouped position costs -/

@[expose] public section
noncomputable section
open scoped Classical BigOperators
open Finset
namespace Ramsey.CorePartition

open CoreCost CoreLocal

variable {I V C : Type} [Fintype V] {p : I → V → ℝ} {c : I × V → C} {r : I → V}
  {A : Table I V} {J : C → C → ℝ}

theorem selected_cell (h : ∀ i, 0 < volume p c i (c (i,r i)))
    {i : I} {u : V} (hu : selected p c r i u ≠ 0) : c (i,u) = c (i,r i) := by
  rw [selected_eq h,restrict] at hu
  exact (in_fibre c i u _).mp (by
    by_contra hn
    rw [ite_eq_right hn] at hu
    contradiction)

theorem supported (h : ∀ i, 0 < volume p c i (c (i,r i)))
    {i j : I} (hij : i ≠ j) {u v : V} (hu : selected p c r i u ≠ 0)
    (hv : selected p c r j v ≠ 0) :
    residual A c J i j u v = rest A (typed c r J) (plan (typed c r J)) i j u v := by
  simp only [residual,rest,typed,plan,ite_eq_right hij,selected_cell h hu,selected_cell h hv]

variable [Fintype I] [Nonempty I] [Fintype C]

theorem assemble (hp : ProductLaw p) (ha : Template A) (hJ : Block J)
    (hr : ∀ i, 0 < volume p c i (c (i,r i))) {δ ν : ℝ} {M n : ℕ}
    (hcost : mass (typed c r J) univ ≤ inputCost p A + δ*(Fintype.card I : ℝ)^2)
    (hfour : mixedC4 (selected p c r) (residual A c J) ≤ δ)
    (hn : 0 < n) (hc : Fintype.card C * n ≤ M)
    (hν : 0 < ν) (hd : δ ≤ ν)
    (hl : δ + 36*(1/(n:ℝ) + 1/(Fintype.card I : ℝ)) ≤ ν)
    (ht : δ + 36*(1/(n:ℝ) + 1/(Fintype.card I : ℝ)) < 16*ν^4) :
    ∃ (g : I → C × Fin n) (E : C × Fin n → C × Fin n → Prop),
      Prepared ν M A (inputCost p A) (selected p c r) g E (typed c r J) := by
  obtain ⟨g,hg,hsize⟩ := grouping (fun i => c (i,r i)) hn
  let R : C × Fin n → C × Fin n → ℝ := fun a b => J a.1 b.1
  have hag (i j : I) (h : g i ≠ g j) : R (g i) (g j) = typed c r J i j := by
    have hne : i ≠ j := fun e => h (congrArg g e)
    rw [typed,ite_eq_right hne]
    exact congrArg₂ J (hg i) (hg j)
  have hb (i j : I) (h : g i ≠ g j) (u v : V) (hu : selected p c r i u ≠ 0)
      (hv : selected p c r j v ≠ 0) :
      residual A c J i j u v = rest A (typed c r J) (plan (typed c r J)) i j u v :=
    supported hr (fun e => h (congrArg g e)) hu hv
  obtain ⟨E,he,hs,h₁,h₂,h₃⟩ := selection (R:=R) (selected_law hp c r) ha
    (typed_kernel hJ c r) (typed_bound hJ c r) (fun _ _ => hJ.symm _ _)
    (fun _ _ => hJ.lo _ _) (fun _ _ => hJ.hi _ _) hag hsize (residual_bound ha hJ c)
    hb hfour hν hl ht
  refine ⟨g,E,?_,he,hs,typed_kernel hJ c r,typed_bound hJ c r,?_,h₁,h₂,h₃⟩
  · rwa [Fintype.card_prod,Fintype.card_fin]
  exact hcost.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_right hd (sq_nonneg _)))

end Ramsey.CorePartition
