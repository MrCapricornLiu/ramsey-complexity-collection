module
public import Ramsey.Expansion.Holes

/-! # A graded greedy basis modulo a subspace -/

@[expose] public section
noncomputable section
open Function Finset Filter
open scoped Classical BigOperators
open Ramsey.ExpansionGraph (neigh unique Expand)

namespace Ramsey.Expansion

variable {P H F : Type} [Fintype P] [Fintype H] [Field F]

/-- The order refines support size; ties are broken by a fixed enumeration. -/
def number (u : Holes P H) : ℕ :=
  (holes u).card * Fintype.card (Holes P H) + (Fintype.equivFin _ u).val

theorem number_lt {u v : Holes P H} (h : (holes u).card < (holes v).card) :
    number u < number v := by
  have hm := Nat.mul_le_mul_right (Fintype.card (Holes P H))
    (show (holes u).card + 1 ≤ (holes v).card from h)
  rw [Nat.add_mul, one_mul] at hm
  have := (Fintype.equivFin _ u).isLt
  unfold number
  omega

theorem number_injective : Injective (number (P := P) (H := H)) := by
  intro u v he
  have hd : (holes u).card = (holes v).card := by
    rcases lt_trichotomy (holes u).card (holes v).card with h | h | h
    · exact (ne_of_lt (number_lt h) he).elim
    · exact h
    · exact (ne_of_lt (number_lt h) he.symm).elim
  unfold number at he
  rw [hd] at he
  exact (Fintype.equivFin _).injective (Fin.ext (Nat.add_left_cancel he))

def earlier (F : Type) [Field F] (u : Holes P H) : Submodule F (Func P H F) :=
  Submodule.span F {f | ∃ v, number v < number u ∧ f = mon F v}

def Standard (K : Submodule F (Func P H F)) (u : Holes P H) : Prop :=
  mon F u ∉ K ⊔ earlier F u

def chosen (K : Submodule F (Func P H F)) : Submodule F (Func P H F) :=
  Submodule.span F (Set.range (fun u : {v // Standard K v} => mon F u.val))

theorem chosen_mem {K : Submodule F (Func P H F)} {u : Holes P H}
    (hu : Standard K u) : mon F u ∈ chosen K :=
  Submodule.subset_span ⟨⟨u,hu⟩,rfl⟩

theorem chosen_top (K : Submodule F (Func P H F)) : chosen K ⊔ K = ⊤ := by
  apply top_unique
  rw [← mon_top]
  apply Submodule.span_le.mpr
  rintro _ ⟨u,rfl⟩
  suffices ∀ n v, number v = n → mon F v ∈ chosen K ⊔ K from this _ u rfl
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro v hv
    by_cases h : Standard K v
    · exact (show chosen K ≤ chosen K ⊔ K from le_sup_left) (chosen_mem h)
    · have hs : K ⊔ earlier F v ≤ chosen K ⊔ K := by
        refine sup_le le_sup_right (Submodule.span_le.mpr ?_)
        rintro _ ⟨w,hw,rfl⟩
        exact ih (number w) (hw.trans_eq hv) _ rfl
      exact hs (not_not.mp h)

theorem chosen_disjoint (K : Submodule F (Func P H F)) : Disjoint (chosen K) K := by
  refine Submodule.disjoint_def.mpr ?_
  intro f hf hK
  obtain ⟨a,ha⟩ := (Submodule.mem_span_range_iff_exists_fun F).mp hf
  let T := univ.filter fun i => a i ≠ 0
  by_cases ht : T.Nonempty
  · obtain ⟨i,hi,hm⟩ := exists_max_image T (fun j => number j.val) ht
    have hne := (mem_filter.mp hi).2
    have hl : ∑ j ∈ univ.erase i, a j • mon F j.val ∈ earlier F i.val := by
      apply Submodule.sum_mem
      intro j hj
      by_cases hj0 : a j = 0
      · rw [hj0, zero_smul]
        exact Submodule.zero_mem _
      have hji : number j.val ≠ number i.val :=
        fun e => (mem_erase.mp hj).1 (Subtype.ext (number_injective e))
      have hlt := lt_of_le_of_ne (hm j (mem_filter.mpr ⟨mem_univ _,hj0⟩)) hji
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨_,hlt,rfl⟩)
    exfalso
    apply i.property
    apply (Submodule.smul_mem_iff _ hne).mp
    rw [← ha, ← sum_erase_add _ _ (mem_univ i)] at hK
    have hk : _ ∈ K ⊔ earlier F i.val :=
      (show K ≤ K ⊔ earlier F i.val from le_sup_left) hK
    have he : _ ∈ K ⊔ earlier F i.val :=
      (show earlier F i.val ≤ K ⊔ earlier F i.val from le_sup_right) hl
    exact (Submodule.add_mem_iff_right _ he).mp hk
  · have hz (i) : a i = 0 := by
      by_contra h
      exact ht ⟨i,mem_filter.mpr ⟨mem_univ _,h⟩⟩
    rw [← ha]
    simp [hz]

theorem chosen_compl (K : Submodule F (Func P H F)) : IsCompl (chosen K) K :=
  isCompl_iff.mpr ⟨chosen_disjoint K, codisjoint_iff.mpr (chosen_top K)⟩

/-- Reduction modulo a subspace, keeping the first possible monomials. -/
def normal (K : Submodule F (Func P H F)) : Func P H F →ₗ[F] Func P H F :=
  (chosen K).projection K (chosen_compl K)

theorem normal_mem (K : Submodule F (Func P H F)) (f : Func P H F) :
    normal K f ∈ chosen K := by
  rw [← Submodule.range_projection (chosen_compl K)]
  exact ⟨f, rfl⟩

theorem sub_normal (K : Submodule F (Func P H F)) (f : Func P H F) :
    f - normal K f ∈ K :=
  Submodule.sub_projection_mem (chosen_compl K) f

theorem normal_zero {K : Submodule F (Func P H F)} {f : Func P H F}
    (h : f ∈ K) : normal K f = 0 :=
  Submodule.projection_apply_right (chosen_compl K) ⟨f,h⟩

theorem normal_fixed {K : Submodule F (Func P H F)} {f : Func P H F}
    (h : f ∈ chosen K) : normal K f = f :=
  Submodule.projection_apply_left (chosen_compl K) ⟨f,h⟩

theorem normal_unique {K : Submodule F (Func P H F)} {f g : Func P H F}
    (h : f - g ∈ K) (hg : g ∈ chosen K) : normal K f = g := by
  have he := normal_zero h
  rw [map_sub, normal_fixed hg, sub_eq_zero] at he
  exact he

end Ramsey.Expansion
