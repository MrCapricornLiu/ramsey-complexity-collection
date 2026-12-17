module
public import Ramsey.Expansion.Weights

/-! # Splitting the product at one coordinate -/

@[expose] public section
noncomputable section
open Function Finset Filter
open scoped Classical BigOperators
open Ramsey.ExpansionGraph (neigh unique Expand)

namespace Ramsey.Expansion

variable {P X F : Type} [Field F] {σ : X → Fin 16} {U : Submodule F (X → F)}

abbrev Rest (P X : Type) (i : P) := {j : P // j ≠ i} → X

def splice (i : P) (u : Rest P X i) (v : X) : P → X :=
  (Equiv.piSplitAt i (fun _ => X)).symm (v,u)

@[simp] theorem splice_self (i : P) (u : Rest P X i) (v : X) : splice i u v i = v := by
  simp [splice,Equiv.piSplitAt_symm_apply]

theorem splice_of_ne {i j : P} (h : j ≠ i) (u : Rest P X i) (v : X) :
    splice i u v j = u ⟨j,h⟩ := by simp [splice,Equiv.piSplitAt_symm_apply,h]

theorem splice_update (i : P) (u : Rest P X i) (v v' : X) :
    update (splice i u v) i v' = splice i u v' := by
  funext j
  by_cases h : j = i
  · subst j
    simp
  · rw [update_of_ne h,splice_of_ne h,splice_of_ne h]

variable [Fintype X] [Fintype P] (W : Weights σ U)

def Weights.restProd (i : P) (u : Rest P X i) (b : P → Fin 16) (x : P → X) : F :=
  ∏ j ∈ univ.erase i, W.w (b j) (x j) (splice i u (x i) j)

theorem Weights.rest_congr {i : P} (u : Rest P X i)
    {b b' : P → Fin 16} {x x' : P → X}
    (hb : ∀ j, j ≠ i → b j = b' j) (hx : ∀ j, j ≠ i → x j = x' j) :
    W.restProd i u b x = W.restProd i u b' x' := by
  apply prod_congr rfl
  intro j hj
  have h := (mem_erase.mp hj).1
  rw [splice_of_ne h,splice_of_ne h,hb j h,hx j h]

theorem Weights.tensor_split (i : P) (b : P → Fin 16) (f : Arr P X F) (x : P → X) :
    W.tensor b f x =
      ∑ u : Rest P X i, W.restProd i u b x *
        ∑ v, W.w (b i) (x i) v * f (splice i u v) := by
  rw [W.tensor_apply, ← (Equiv.piSplitAt i (fun _ => X)).symm.sum_comp,
    Fintype.sum_prod_type_right]
  refine sum_congr rfl fun u _ => ?_
  rw [Finset.mul_sum]
  refine sum_congr rfl fun v _ => ?_
  change (∏ j, W.w (b j) (x j) (splice i u v j)) * f (splice i u v) = _
  rw [← prod_erase_mul _ _ (mem_univ i),splice_self,mul_assoc]
  refine congrArg (· * _) ?_
  apply prod_congr rfl
  intro j hj
  have h := (mem_erase.mp hj).1
  rw [splice_of_ne h,splice_of_ne h]

theorem Weights.tensor_low {i : P} {b b' : P → Fin 16} {f : Arr P X F}
    (hl : f ∈ low U i) (hb : ∀ j, j ≠ i → b j = b' j) (x : P → X) :
    W.tensor b f x = W.tensor b' f x := by
  rw [W.tensor_split i,W.tensor_split i]
  refine sum_congr rfl fun u _ => ?_
  have hu : (fun v => f (splice i u v)) ∈ U := by
    simpa only [splice_update] using hl (splice i u (x i))
  rw [W.rest_congr u hb (fun _ _ => rfl), W.reproduce _ _ _ hu,W.reproduce _ _ _ hu]

theorem Weights.tensor_box {S : Finset P} {b b' : P → Fin 16} {f : Arr P X F}
    (hf : f ∈ boxSpace U S) (hb : ∀ j ∈ S, b j = b' j) (x : P → X) :
    W.tensor b f x = W.tensor b' f x := by
  have step (T : Finset P) (ht : ∀ i ∈ T, i ∉ S) :
      ∀ c : P → Fin 16, (∀ i ∉ T, c i = b' i) → W.tensor c f x = W.tensor b' f x := by
    induction T using Finset.induction_on with
    | empty =>
      intro c e
      rw [show c = b' from funext fun i => e i (notMem_empty _)]
    | @insert i T hi ih =>
      intro c e
      have hl := mem_box.mp hf i (ht i (mem_insert_self _ _))
      refine (W.tensor_low hl (b' := update c i (b' i)) (fun j hj =>
        (update_of_ne hj _ _).symm) x).trans ?_
      refine ih (fun j hj => ht j (mem_insert_of_mem hj)) _ ?_
      intro j hj
      by_cases h : j = i
      · subst j
        simp
      · rw [update_of_ne h]
        exact e j (by simp [h,hj])
  apply step (univ \ S) (fun i hi => (mem_sdiff.mp hi).2)
  intro i hi
  exact hb i (by simpa using hi)

theorem Weights.tensor_at {i : P} {b : P → Fin 16} (f : Arr P X F)
    (x : P → X) {v : X} (hv : σ v = b i) :
    W.tensor b f (update x i v) =
      ∑ u : Rest P X i, W.restProd i u b x * f (splice i u v) := by
  rw [W.tensor_split i]
  refine sum_congr rfl fun u _ => ?_
  rw [W.rest_congr u (fun _ _ => rfl)
      (show ∀ j, j ≠ i → update x i v j = x j from fun _ hj => update_of_ne hj _ _),
    update_self, W.point _ _ hv (fun z => f (splice i u z))]

/-- The extra update in this formula is essential. It allows multiplication
on an arbitrary line, even when its i-section is outside the code. -/
theorem Weights.tensor_gate (i : P) (d : X → F) (b : P → Fin 16)
    (f : Arr P X F) (x : P → X) :
    W.tensor b (gate i d f) x =
      ∑ v, W.tensor b f (update x i v) * (W.w (b i) (x i) v * d v) := by
  rw [W.tensor_split i]
  simp_rw [Finset.mul_sum,gate_apply,splice_self]
  rw [Finset.sum_comm]
  apply sum_congr rfl
  intro v _
  by_cases hv : σ v = b i
  · rw [W.tensor_at f x hv,Finset.sum_mul]
    apply sum_congr rfl
    intro u _
    ring
  · simp [W.support _ _ _ hv]

end Ramsey.Expansion
