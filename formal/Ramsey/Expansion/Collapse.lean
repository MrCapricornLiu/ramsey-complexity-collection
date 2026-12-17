module
public import Ramsey.Expansion.Core

/-! # One linear reduction for all low-width lines -/

@[expose] public section
noncomputable section
open Function Finset Filter
open scoped Classical BigOperators
open Ramsey.ExpansionGraph (neigh unique Expand)

namespace Ramsey.Expansion

variable {P H F : Type} [Field F] [Fintype P] [Fintype H] {E : P → Fin 16 → H} {R : ℕ}

/-- Choose a local reduction separately on each basis vector and then extend
linearly. The graph expansion controls where these choices agree. -/
def collapse (E : P → Fin 16 → H) (R : ℕ) (F : Type) [Field F] :
    Func P H F →ₗ[F] Func P H F :=
  (monBasis P H F).constr F fun u => reduce E F (core E R (holes u)) (mon F u)

theorem collapse_mon (E : P → Fin 16 → H) (R : ℕ) (u : Holes P H) :
    collapse E R F (mon F u) = reduce E F (core E R (holes u)) (mon F u) := by
  unfold collapse
  conv => lhs; arg 2; rw [← monBasis_apply]
  exact Module.Basis.constr_basis _ _ _ _

theorem collapse_local (he : Expand E R) {S : Finset H} (hs : S.card ≤ R)
    {A : Finset P} (ha : A.card ≤ R) (hc : core E R S ⊆ A)
    {f : Func P H F} (hf : Uses S f) : collapse E R F f = reduce E F A f := by
  refine Submodule.span_induction
    (p := fun g _ => collapse E R F g = reduce E F A g)
    ?_ (by rw [map_zero,map_zero]) ?_ ?_ hf.in_attached
  · rintro _ ⟨u,hu,rfl⟩
    rw [collapse_mon]
    exact (reduce_core he ((card_le_card hu).trans hs) ha ((core_mono _ _ hu).trans hc)
      (mon_uses u)).symm
  · intro g k _ _ hg hk
    rw [map_add,map_add,hg,hk]
  · intro a g _ hg
    rw [map_smul,map_smul,hg]

theorem collapse_core (he : Expand E R) {S : Finset H} (hs : S.card ≤ R)
    {f : Func P H F} (hf : Uses S f) : collapse E R F f = reduce E F (core E R S) f :=
  collapse_local he hs (covered_core he hs).1 (Subset.refl _) hf

theorem collapse_one (F : Type) [Field F] (he : Expand E R) :
    collapse E R F 1 = 1 := by
  have h : Uses (∅ : Finset H) (1 : Func P H F) := Uses.const _ _
  rw [collapse_core he (by simp) h,core_empty he,reduce_empty]

theorem collapse_kill (hR : 40 ≤ R) (he : Expand E R)
    {p q : P} {f : Func P H F} (hf : Uses (neigh E p ∪ neigh E q) f)
    (hz : ∀ y, served E p y → served E q y → f y = 0) :
    collapse E R F f = 0 := by
  let S := neigh E p ∪ neigh E q
  have hs : S.card ≤ R := (card_union_le _ _).trans (by
    have := card_neigh E p
    have := card_neigh E q
    omega)
  let C := core E R S
  let A := insert p (insert q C)
  have hA : A.card ≤ R := by
    have hc : 2*C.card ≤ S.card := card_core he hs
    have h₁ := card_insert_le p (insert q C)
    have h₂ := card_insert_le q C
    unfold A
    omega
  have hCA : C ⊆ A := (subset_insert q C).trans (subset_insert p _)
  rw [collapse_local he hs hA hCA hf]
  apply normal_zero
  exact fun y hy => hz y (hy p (mem_insert_self _ _))
    (hy q (mem_insert_of_mem (mem_insert_self _ _)))

theorem collapse_mul_local (he : Expand E R)
    {S T : Finset H} {f g : Func P H F}
    (hf : Uses S f) (hg : Uses T g) (hsize : 17*S.card + T.card ≤ R) :
    collapse E R F (f * g) = collapse E R F (collapse E R F f * g) := by
  have hs : S.card ≤ R := by omega
  let C := core E R S
  let U := S ∪ neighborhood E C
  have hst : S ⊆ U ∪ T := (subset_union_left (s₂ := neighborhood E C)).trans subset_union_left
  have hc : 2*C.card ≤ S.card := card_core he hs
  have hu : (U ∪ T).card ≤ R := by
    have h₁ := card_union_le U T
    have h₂ : U.card ≤ S.card + (neighborhood E C).card := card_union_le _ _
    have h₃ := card_neighborhood E C
    omega
  have hfu : Uses U f := hf.mono subset_union_left
  have hfr : Uses U (collapse E R F f) := by
    rw [collapse_core he hs hf]
    exact reduce_uses hf E C
  rw [collapse_core he hu (hfu.mul hg),collapse_core he hu (hfr.mul hg)]
  apply sub_eq_zero.mp
  rw [← map_sub]
  apply normal_zero
  intro y hy
  have hy' : sat E C y := fun p hp => hy p (core_mono E R hst hp)
  rw [Pi.sub_apply, Pi.mul_apply, Pi.mul_apply, collapse_core he hs hf,
    reduce_eq hy', sub_self]

/-- Linear combinations of functions reading at most q holes each. -/
def narrow (P H F : Type) [Field F] (q : ℕ) : Submodule F (Func P H F) :=
  Submodule.span F {f | ∃ S : Finset H, S.card ≤ q ∧ Uses S f}

omit [Fintype P] [Fintype H] in
theorem Uses.narrow {q : ℕ} {S : Finset H} {f : Func P H F}
    (hf : Uses S f) (hs : S.card ≤ q) : f ∈ narrow P H F q :=
  Submodule.subset_span ⟨_,hs,hf⟩

theorem collapse_mul (he : Expand E R)
    {q : ℕ} {T : Finset H} {f g : Func P H F}
    (hf : f ∈ narrow P H F q) (hg : Uses T g) (hsize : 17*q + T.card ≤ R) :
    collapse E R F (f * g) = collapse E R F (collapse E R F f * g) := by
  refine Submodule.span_induction
    (p := fun u _ => collapse E R F (u * g) = collapse E R F (collapse E R F u * g))
    ?_ (by simp) ?_ ?_ hf
  · rintro u ⟨S,hs,hu⟩
    exact collapse_mul_local he hu hg (by omega)
  · intro u v _ _ hu hv
    rw [add_mul,map_add,map_add,add_mul,map_add,hu,hv]
  · intro a u _ hu
    rw [smul_mul_assoc,map_smul,map_smul,smul_mul_assoc,map_smul,hu]

theorem collapse_mul_zero (hR : 40 ≤ R) (he : Expand E R)
    {f g : Func P H F} (hf : f ∈ narrow P H F (16 * (R / 512)))
    (hz : collapse E R F f = 0) {p : P} (hg : Uses (neigh E p) g) :
    collapse E R F (f * g) = 0 := by
  have hsize : 17*(16*(R / 512)) + (neigh E p).card ≤ R := by
    have := card_neigh E p
    omega
  rw [collapse_mul he hf hg hsize,hz,zero_mul,map_zero]

end Ramsey.Expansion
