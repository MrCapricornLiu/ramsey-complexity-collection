module
public import Ramsey.CellDag.BatchGoal

/-! # Separating every subset of an interpolation block -/

@[expose] public section
noncomputable section
open scoped Classical BigOperators
open Function Finset Filter
namespace Ramsey.CellBatch
open CellDag BinaryRamsey Local Local.Search
open Parity (K V Func)

variable {σ τ : Type} {d : ℕ}

/-- A selector for one value of one bit. -/
def literal (i : σ) (c : Bool) : Func σ := fun x => if x i = c then 1 else 0

theorem literal_mem (i : σ) (c : Bool) : literal i c ∈ V σ 1 := by
  cases c
  · have h : literal i false = 1 - Parity.coord i := by
      funext x
      cases e : x i <;> simp [literal,Parity.coord,e]
    rw [h]
    exact Submodule.sub_mem _ (Parity.one_V _ _) (Parity.coord_V _)
  · exact Parity.coord_V _

/-- Each point gets a different literal, equal to one there and zero at the
outside point. The sum of the resulting interpolants is one on the whole set. -/
theorem separate (S : Finset (σ → Bool))
    (h : ∀ y ∈ S, ∃ f ∈ V σ d, ∀ w ∈ S, f w = if w = y then 1 else 0)
    (x : σ → Bool) (hx : x ∉ S) :
    ∃ f ∈ V σ (d+1), f x = 0 ∧ ∀ y ∈ S, f y = 1 := by
  choose p hp he using fun y : S => h y y.property
  have neq (y : S) : ∃ i, x i ≠ y.val i :=
    Function.ne_iff.mp (show x ≠ y.val from fun e => hx (e.symm ▸ y.property))
  choose i hi using neq
  refine ⟨∑ y : S, p y * literal (i y) (y.val (i y)),?_,?_,?_⟩
  · exact Submodule.sum_mem _ fun y _ => Parity.mul_V (hp y) (literal_mem _ _)
  · rw [Finset.sum_apply]
    exact sum_eq_zero fun y _ => by simp [literal, hi y]
  · intro w hw
    rw [Finset.sum_apply,Fintype.sum_eq_single (⟨w,hw⟩ : S)]
    · simp [he _ w hw,literal]
    intro y hy
    have hn : w ≠ y.val := fun e => hy (Subtype.ext e.symm)
    simp [he _ w hw,hn]

/-- Renaming the variables preserves the degree bound. -/
theorem pull (e : σ → τ) {f : Func σ} (h : f ∈ V σ d) :
    (fun x : τ → Bool => f (x ∘ e)) ∈ V τ d := by
  obtain ⟨P,hP,rfl⟩ := Parity.V_rep h
  have he : booleanEval (MvPolynomial.rename e P) =
      fun x : τ → Bool => booleanEval P (x ∘ e) := by
    funext x
    simp [booleanEval,MvPolynomial.eval_rename,Function.comp_def]
  rw [← he]
  exact booleanEval_mem_rm _ ((MvPolynomial.totalDegree_rename_le _ _).trans hP)

end Ramsey.CellBatch
