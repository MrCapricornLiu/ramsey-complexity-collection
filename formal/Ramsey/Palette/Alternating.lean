module
public import Ramsey.Palette.Groups

@[expose] public section

/-! # Alternating weights on injections, including characteristic two -/

noncomputable section
open Function Equiv Finset
namespace Ramsey.Palette

variable {ι C F : Type} [DecidableEq ι] [DecidableEq C] [Field F]
variable {T D J : Finset ι} {R B : Finset C} {U : Submodule F (C → F)}

namespace Groups

variable [Fintype C] (G : Groups T D R B)

def perms : Finset (Perm C) :=
  univ.filter fun p => ∀ c, G.tag (p c) = G.tag c

omit [DecidableEq ι] in
theorem perms_iff (p : Perm C) : p ∈ G.perms ↔ ∀ c, G.tag (p c) = G.tag c := by
  simp only [perms,mem_filter,mem_univ,true_and]

/-- A signed sum, with no division by the group order. -/
def alt : Arr ι C F →ₗ[F] F where
  toFun f := ∑ p ∈ G.perms, ((Perm.sign p : ℤ) : F) * f (G.point p)
  map_add' f g := by simp only [Pi.add_apply, mul_add, sum_add_distrib]
  map_smul' r f := by
    simp only [Pi.smul_apply,smul_eq_mul,RingHom.id_apply,mul_sum]
    exact sum_congr rfl (fun p _ => mul_left_comm _ _ _)

theorem alt_low (hu : ∀ f ∈ U, ∀ x y, f x = f y) {j : ι} (hj : j ∈ T)
    {f : Arr ι C F} (hf : f ∈ low U j) : G.alt f = 0 := by
  let e := swap (G.a j) (G.tag (G.a j))
  change ∑ p ∈ G.perms, ((Perm.sign p : ℤ) : F) * f (G.point p) = 0
  refine sum_involution (fun p _ => p * e) ?_ ?_ ?_ ?_
  · intro p _
    have ht := hu _ (hf (G.point p)) (p (G.tag (G.a j))) (G.point p j)
    rw [update_eq_self] at ht
    rw [show G.point (p * e) = _ from G.swap_point p hj, ht,
      Perm.sign_mul, Perm.sign_swap (G.different hj)]
    simp
  · intro p _ _ he
    have ht := congrArg (fun τ : Perm C => τ (G.a j)) he
    simp only [e,Perm.mul_apply,swap_apply_left] at ht
    exact G.different hj (p.injective ht).symm
  · intro p hp
    apply (G.perms_iff _).mpr
    intro c
    rw [Perm.mul_apply,(G.perms_iff _).mp hp, G.swap_tag hj c]
  · intro p _
    rw [mul_assoc,swap_mul_self,mul_one]

theorem alt_mix (hu : ∀ f ∈ U, ∀ x y, f x = f y) (hj : J ⊆ T)
    {f : Arr ι C F} (hf : f ∈ mix U (board id R) T J) : G.alt f = 0 := by
  obtain ⟨b,hb,g,hg,rfl⟩ := Submodule.mem_sup.mp hf
  have he : lows U J ≤ LinearMap.ker (G.alt (F := F)) :=
    iSup₂_le fun _ hj' _ hf' => G.alt_low hu (hj hj') hf'
  rw [map_add,show G.alt g = 0 from he hg,add_zero]
  apply sum_eq_zero
  intro p hp
  rw [hb _ (G.legal ((G.perms_iff _).mp hp)),mul_zero]

/-- If the evaluation of f at our tuple is one and all other summands
vanish, this witnesses non-membership in the mixed space. -/
theorem alt_unique {f : Arr ι C F} (hc : f (G.point 1) = 1)
    (ht : ∀ p ∈ G.perms, f (G.point p) ≠ 0 → p = 1) :
    G.alt f = 1 := by
  change ∑ p ∈ G.perms, ((Perm.sign p : ℤ) : F) * f (G.point p) = 1
  rw [sum_eq_single_of_mem 1 ((G.perms_iff _).mpr (fun _ => rfl))]
  · simp [hc]
  intro p hp hn
  rw [show f (G.point p) = 0 from by_contra (fun h => hn (ht p hp h)),mul_zero]

end Groups
end Ramsey.Palette
