module
public import Ramsey.Channel.Increase

/-! # Symmetries of the extrinsic events -/

@[expose] public section
noncomputable section
open scoped Classical BigOperators
open Finset Function Module Submodule
namespace Ramsey.Channel
open Threshold

variable {I : Type}

/-- Coordinate automorphisms need not act doubly transitively. -/
def Auto (C : Code I) (e : Equiv.Perm I) : Prop :=
  ∀ z, z ∘ e ∈ C ↔ z ∈ C

def Moves (C : Code I) : Prop :=
  ∀ i j, ∃ e : Equiv.Perm I, Auto C e ∧ e i = j

def Many (C : Code I) (M : ℝ) : Prop :=
  ∀ i j, j ≠ i → ∃ S : Finset I, M ≤ (S.card : ℝ) ∧
    ∀ k ∈ S, ∃ e : Equiv.Perm I, Auto C e ∧ e i = i ∧ e j = k

theorem Auto.symm {C : Code I} {e : Equiv.Perm I} (h : Auto C e) : Auto C e.symm := by
  intro z
  simpa [Function.comp_def] using (h (z ∘ e.symm)).symm

theorem Auto.active_iff {C : Code I} {e : Equiv.Perm I} (h : Auto C e)
    (x : I → Bool) (i : I) : active (short C (x ∘ e)) i ↔ active (short C x) (e i) := by
  have one {v : Equiv.Perm I} (hv : Auto C v) (x : I → Bool) (i : I)
      (ha : active (short C x) (v i)) : active (short C (x ∘ v)) i := by
    obtain ⟨z,hz,hz'⟩ := ha
    exact ⟨z ∘ v,⟨(hv _).mpr hz.1,fun j => hz.2 (v j)⟩,hz'⟩
  refine ⟨fun ha => ?_, one h x i⟩
  simpa [Function.comp_def] using one h.symm (x ∘ e) (e i) (by simpa using ha)

variable [DecidableEq I]

theorem update_pre (x : I → Bool) (e : Equiv.Perm I) (i : I) (a : Bool) :
    update (x ∘ e) i a = (update x (e i) a) ∘ e := by
  funext j
  by_cases h : j = i
  · simp [h]
  simp [h,e.injective.ne h]

theorem Auto.extrinsic_eq {C : Code I} {e : Equiv.Perm I} (h : Auto C e)
    (x : I → Bool) (i : I) : extrinsic C i (x ∘ e) = extrinsic C (e i) x := by
  simp [extrinsic,update_pre,h.active_iff]

variable [Fintype I]

theorem avg_perm (e : Equiv.Perm I) (p : ℝ) (f : (I → Bool) → ℝ) :
    avg p f = avg p (fun x => f (x ∘ e)) := by
  rw [expand,expand]
  symm
  let E := Equiv.arrowCongr e.symm (Equiv.refl Bool)
  apply Fintype.sum_equiv E
  intro x
  change weight p x * f (x ∘ e) = weight p (x ∘ e) * f (x ∘ e)
  rw [show weight p (x ∘ e) = weight p x from Equiv.prod_comp e (fun i => mass p (x i))]

theorem Moves.same {C : Code I} (h : Moves C) (p : ℝ) (i j : I) :
    prob p (extrinsic C i) = prob p (extrinsic C j) := by
  obtain ⟨e,he,rfl⟩ := h i j
  rw [prob,prob,avg_perm e]
  simp only [he.extrinsic_eq]

theorem Auto.influence_eq {C : Code I} {e : Equiv.Perm I} (h : Auto C e)
    (p : ℝ) (i j : I) :
    influence p (extrinsic C i) j = influence p (extrinsic C (e i)) (e j) := by
  rw [influence,influence,avg_perm e]
  simp only [update_pre,h.extrinsic_eq]

theorem self_ignored (C : Code I) (p : ℝ) (i : I) :
    influence p (extrinsic C i) i = 0 := by
  simp [influence,extrinsic,update_idem,constant]

theorem influence_nonneg (f : (I → Bool) → Bool) {p : ℝ} (hp : p ∈ Set.Icc 0 1) (i : I) :
    0 ≤ influence p f i :=
  sum_nonneg fun x _ => mul_nonneg (nonnegative hp x) (abs_nonneg _)

theorem Many.le_sum {C : Code I} {M p : ℝ} (h : Many C M)
    (hp : p ∈ Set.Icc 0 1) (i j : I) (hj : j ≠ i) :
    M * influence p (extrinsic C i) j ≤ ∑ k, influence p (extrinsic C i) k := by
  obtain ⟨S,hS,he⟩ := h i j hj
  calc
    _ ≤ (S.card : ℝ) * influence p (extrinsic C i) j :=
      mul_le_mul_of_nonneg_right hS (influence_nonneg _ hp _)
    _ = ∑ k ∈ S, influence p (extrinsic C i) j := by simp
    _ = ∑ k ∈ S, influence p (extrinsic C i) k := by
      apply sum_congr rfl
      intro k hk
      obtain ⟨e,ha,h₁,h₂⟩ := he k hk
      simpa [h₁,h₂] using ha.influence_eq p i j
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg (subset_univ S)
      (fun k _ _ => influence_nonneg _ hp k)

end Ramsey.Channel
