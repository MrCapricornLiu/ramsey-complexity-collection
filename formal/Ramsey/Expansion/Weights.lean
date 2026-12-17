module
public import Ramsey.Expansion.BoardGoal

/-! # Interpolation weights on port fibres -/

@[expose] public section
noncomputable section
open Function Finset Filter
open scoped Classical BigOperators
open Ramsey.ExpansionGraph (neigh unique Expand)

namespace Ramsey.Expansion

variable {P X F : Type} [Field F] [Fintype X] {σ : X → Fin 16} {U : Submodule F (X → F)}

/-- A row supported on the requested fibre. At points of that same fibre
the row is the point mass, even on functions outside the code. -/
structure Weights (σ : X → Fin 16) (U : Submodule F (X → F)) where
  w : Fin 16 → X → X → F
  support : ∀ c x y, σ y ≠ c → w c x y = 0
  point : ∀ c x, σ x = c → ∀ g : X → F, ∑ y, w c x y * g y = g x
  reproduce : ∀ c x, ∀ g ∈ U, ∑ y, w c x y * g y = g x

theorem weights_exist (h : Palette.Rich σ U) : Nonempty (Weights σ U) := by
  choose T hT a ha using h.interpolate
  let w : Fin 16 → X → X → F := fun c x y =>
    if σ x = c then (if y = x then 1 else 0) else
    if y ∈ T c then a c x y else 0
  refine ⟨w,?_,?_,?_⟩
  · intro c x y hy
    have hn : y ∉ T c := fun ht => hy (hT c y ht)
    by_cases hx : σ x = c
    · have hne : y ≠ x := fun e => hy (e ▸ hx)
      simp [w,hx,hne]
    · simp [w,hx,hn]
  · intro c x hx g
    simp [w,hx]
  · intro c x g hg
    by_cases hx : σ x = c
    · simp [w,hx]
    · rw [← sum_subset (subset_univ (T c)) (fun y _ hy => by simp [w,hx,hy])]
      refine (sum_congr rfl ?_).trans (ha c _ hg x).symm
      exact fun y hy => by simp [w,hx,hy]

variable [Fintype P] (W : Weights σ U)

/-- For each tuple of port names, take the product of the corresponding rows. -/
def Weights.tensor (b : P → Fin 16) : Arr P X F →ₗ[F] Arr P X F where
  toFun f x := ∑ u, (∏ i, W.w (b i) (x i) (u i)) * f u
  map_add' f g := by ext x; simp [mul_add,sum_add_distrib]
  map_smul' d f := by ext x; simp [Finset.mul_sum,mul_left_comm]

theorem Weights.tensor_apply (b : P → Fin 16) (f : Arr P X F) (x : P → X) :
    W.tensor b f x = ∑ u, (∏ i, W.w (b i) (x i) (u i)) * f u := rfl

theorem Weights.tensor_one (hu : (1 : X → F) ∈ U) (b : P → Fin 16) :
    W.tensor b 1 = 1 := by
  funext x
  have hn (i : P) : ∑ y, W.w (b i) (x i) y = 1 := by
    simpa using W.reproduce (b i) (x i) _ hu
  rw [W.tensor_apply]
  simp only [Pi.one_apply,mul_one]
  rw [← Fintype.prod_sum (κ := fun _ : P => X) (fun i y => W.w (b i) (x i) y)]
  simp [hn]

theorem Weights.tensor_zero {b : P → Fin 16} {f : Arr P X F}
    (hz : ∀ u, (∀ i, σ (u i) = b i) → f u = 0) (x : P → X) :
    W.tensor b f x = 0 := by
  rw [W.tensor_apply]
  apply sum_eq_zero
  intro u _
  by_cases he : ∀ i, σ (u i) = b i
  · rw [hz _ he,mul_zero]
  · push Not at he
    obtain ⟨i,hi⟩ := he
    rw [prod_eq_zero (mem_univ i) (W.support _ _ _ hi), zero_mul]

end Ramsey.Expansion
