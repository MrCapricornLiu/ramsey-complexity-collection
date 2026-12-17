module
public import Ramsey.Expansion.Collapse
public import Ramsey.Expansion.Tensor

/-! # Lifting block functions to the assignments of holes -/

@[expose] public section
noncomputable section
open Function Finset Filter
open scoped Classical BigOperators
open Ramsey.ExpansionGraph (neigh unique Expand)

namespace Ramsey.Expansion

variable {P H X F : Type} [Field F] [Fintype P] [Fintype X]
  {σ : X → Fin 16} {U : Submodule F (X → F)}
  (W : Weights σ U) (E : P → Fin 16 → H)

def ports (E : P → Fin 16 → H) (y : Holes P H) : P → Fin 16 := fun p => select E p y

def Weights.lift (x : P → X) : Arr P X F →ₗ[F] Func P H F where
  toFun f y := W.tensor (ports E y) f x
  map_add' f g := by funext y; rw [map_add]; rfl
  map_smul' a f := by funext y; rw [map_smul]; rfl

theorem Weights.lift_apply (x : P → X) (f : Arr P X F) (y : Holes P H) :
    W.lift E x f y = W.tensor (ports E y) f x := rfl

theorem Weights.lift_one (hu : (1 : X → F) ∈ U) (x : P → X) :
    W.lift E x 1 = 1 := by
  funext y
  rw [W.lift_apply,W.tensor_one hu]
  rfl

theorem Weights.lift_box {S : Finset P} {f : Arr P X F} (hf : f ∈ boxSpace U S)
    (x : P → X) : Uses (neighborhood E S) (W.lift E x f) := by
  intro y z e
  apply W.tensor_box hf
  intro i hi
  exact select_uses E i _ _ (fun h hh => e h (mem_neighborhood.mpr ⟨i,hi,hh⟩))

theorem Weights.lift_width {q : ℕ} {f : Arr P X F} (hf : f ∈ widthSpace U q)
    (x : P → X) : W.lift E x f ∈ narrow P H F (16*q) := by
  suffices widthSpace U q ≤ (narrow P H F (16*q)).comap (W.lift E x) from this hf
  exact iSup₂_le fun S hs _ hg =>
    (W.lift_box E hg x).narrow ((card_neighborhood E S).trans (Nat.mul_le_mul_left 16 hs))

def Weights.factor (i : P) (d : X → F) (x : P → X) (v : X) : Func P H F :=
  fun y => W.w (select E i y) (x i) v * d v

omit [Fintype P] in
theorem Weights.factor_uses (i : P) (d : X → F) (x : P → X) (v : X) :
    Uses (neigh E i) (W.factor E i d x v) := by
  intro y z e
  unfold Weights.factor
  rw [select_uses E i y z e]

theorem Weights.lift_gate (i : P) (d : X → F) (f : Arr P X F) (x : P → X) :
    W.lift E x (gate i d f) =
      ∑ v, W.lift E (update x i v) f * W.factor E i d x v := by
  funext y
  rw [W.lift_apply,W.tensor_gate,Finset.sum_apply]
  rfl

theorem Weights.lift_pair {i j : P} {f : Arr P X F} (hf : f ∈ boxSpace U {i,j})
    (x : P → X) : Uses (neigh E i ∪ neigh E j) (W.lift E x f) := by
  apply (W.lift_box E hf x).mono
  intro h hh
  obtain ⟨p,hp,he⟩ := mem_neighborhood.mp hh
  rcases mem_insert.mp hp with rfl | hp
  · exact mem_union_left _ he
  · rw [mem_singleton.mp hp] at he
    exact mem_union_right _ he

theorem Weights.lift_collision {i j : P} (hij : i ≠ j) {f : Arr P X F}
    (hf : ∀ u, E i (σ (u i)) ≠ E j (σ (u j)) → f u = 0)
    (x : P → X) (y : Holes P H) (hi : served E i y) (hj : served E j y) :
    W.lift E x f y = 0 := by
  rw [W.lift_apply]
  apply W.tensor_zero
  intro u hu
  apply hf
  rw [hu i,hu j]
  exact select_ne hi hj hij

variable [Fintype H] {R : ℕ}

/-- The invariant for every evaluation point. -/
def Weights.killed (R : ℕ) (f : Arr P X F) : Prop :=
  ∀ x : P → X, collapse E R F (W.lift E x f) = 0

theorem Weights.killed_pair (hR : 40 ≤ R) (he : Expand E R)
    {i j : P} (hij : i ≠ j) {f : Arr P X F} (hb : f ∈ boxSpace U {i,j})
    (hf : ∀ u, E i (σ (u i)) ≠ E j (σ (u j)) → f u = 0) :
    W.killed E R f :=
  fun x => collapse_kill hR he (W.lift_pair E hb x) (W.lift_collision E hij hf x)

theorem Weights.killed_gate (hR : 40 ≤ R) (he : Expand E R)
    {f : Arr P X F} (hk : W.killed E R f) (hw : f ∈ widthSpace U (R/512 - 1))
    (i : P) (d : X → F) : W.killed E R (gate i d f) := by
  intro x
  rw [W.lift_gate,map_sum]
  apply sum_eq_zero
  intro v _
  apply collapse_mul_zero hR he _ (hk _) (W.factor_uses E i d x v)
  have hw' : f ∈ widthSpace U (R/512) := by
    suffices widthSpace U (R/512 - 1) ≤ widthSpace U (R/512) from this hw
    exact iSup₂_le fun S hs => box_le_width _ (hs.trans (Nat.sub_le _ _))
  exact W.lift_width E hw' _

theorem Weights.killed_linear {f g : Arr P X F}
    (hf : W.killed E R f) (hg : W.killed E R g) (c d : F) :
    W.killed E R (c • f + d • g) := by
  intro x
  rw [map_add,map_smul,map_smul,map_add,map_smul,map_smul,hf x,hg x]
  simp

theorem Weights.killed_zero : W.killed E R 0 := by
  intro x
  rw [map_zero,map_zero]

theorem Weights.not_killed_one [Nonempty X] (he : Expand E R) (hu : (1 : X → F) ∈ U) :
    ¬ W.killed E R 1 := by
  intro hk
  have hz := hk (fun _ => Classical.arbitrary X)
  rw [W.lift_one E hu,collapse_one F he] at hz
  exact one_ne_zero (congrFun hz (fun _ => none))

end Ramsey.Expansion
