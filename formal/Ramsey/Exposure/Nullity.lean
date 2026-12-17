module
public import Ramsey.Exposure.Powers

/-! # Increment, monotonicity and supermodularity of rank loss -/

@[expose] public section
noncomputable section
open scoped Classical BigOperators
open Function Finset Filter Module Submodule
namespace Ramsey.Exposure
open Triangular Guards

variable {I : Type} {h t r : ℕ} {A B : Finset I} {i : I}

def plane (v : I → Addr h) (A : Finset I) := span K (v '' (A : Set I))

def stall (U : Plane h) (v : Addr h) : ℕ := if v ∈ U then 1 else 0

theorem plane_mem (v : I → Addr h) (hi : i ∈ A) : v i ∈ plane v A :=
  subset_span ⟨i,hi,rfl⟩

theorem plane_mono (v : I → Addr h) (hs : A ⊆ B) : plane v A ≤ plane v B :=
  span_mono (Set.image_mono (coe_subset.mpr hs))

theorem plane_rank (v : I → Addr h) (A : Finset I) : finrank K (plane v A) ≤ A.card := by
  unfold plane
  rw [← coe_image]
  exact (finrank_span_finset_le_card _).trans card_image_le

theorem nu_rank (v : I → Addr h) (A : Finset I) :
    nullity v A + finrank K (plane v A) = A.card :=
  Nat.sub_add_cancel (plane_rank _ _)

section
variable [DecidableEq I]

theorem nu_insert (v : I → Addr h) (hi : i ∉ A) :
    nullity v (insert i A) = nullity v A + stall (plane v A) (v i) := by
  have ha := nu_rank v A
  have hb := nu_rank v (insert i A)
  rw [card_insert_of_notMem hi] at hb
  by_cases h : v i ∈ plane v A
  · have e : plane v (insert i A) = plane v A := by
      unfold plane
      rw [coe_insert,Set.image_insert_eq,span_insert_eq_span h]
    rw [e] at hb
    rw [stall,ite_eq_left h]
    omega
  have hs : plane v A < plane v (insert i A) :=
    lt_of_le_not_ge (plane_mono v (subset_insert _ _)) (fun e => h
      (e (plane_mem v (mem_insert_self _ _))))
  have := finrank_lt_finrank_of_lt hs
  have he : finrank K (plane v (insert i A)) ≤ finrank K (plane v A) + 1 := by
    unfold plane
    rw [coe_insert,Set.image_insert_eq,span_insert]
    have hk := finrank_sup_add_finrank_inf_eq (K ∙ v i) (plane v A)
    have hv : v i ≠ 0 := fun e => h (e.symm ▸ zero_mem _)
    rw [finrank_span_singleton hv] at hk
    unfold plane at hk
    omega
  rw [stall,ite_eq_right h]
  omega

theorem nu_super (v : I → Addr h) (A B : Finset I) :
    nullity v A + nullity v B ≤ nullity v (A ∪ B) + nullity v (A ∩ B) := by
  have he : plane v (A ∪ B) = plane v A ⊔ plane v B := by
    unfold plane
    rw [coe_union,Set.image_union,span_union]
  have hs : plane v (A ∩ B) ≤ plane v A ⊓ plane v B :=
    le_inf (plane_mono v inter_subset_left) (plane_mono v inter_subset_right)
  have h₁ := finrank_sup_add_finrank_inf_eq (plane v A) (plane v B)
  rw [← he] at h₁
  have h₂ := finrank_mono hs
  have := nu_rank v A
  have := nu_rank v B
  have := nu_rank v (A ∪ B)
  have := nu_rank v (A ∩ B)
  have := card_union_add_card_inter A B
  omega

theorem g_super (x : Labels I t r) (A B : Finset I) :
    g x A + g x B ≤ g x (A ∪ B) + g x (A ∩ B) := by
  unfold g
  rw [← sum_add_distrib,← sum_add_distrib]
  apply sum_le_sum
  intro l _
  have := nu_super (row x l) A B
  have := nu_super (col x l) A B
  omega

theorem nu_inc (v : I → Addr h) (A B : Finset I) :
    nullity v (A ∪ B) ≤ nullity v A + B.card := by
  have := nu_rank v A
  have := nu_rank v (A ∪ B)
  have := finrank_mono (plane_mono v (subset_union_left (s₂:=B) (s₁:=A)))
  have := card_union_le A B
  omega

theorem g_inc (x : Labels I t r) (A B : Finset I) :
    g x (A ∪ B) ≤ g x A + 2*r*B.card := by
  have he : 2*r*B.card = ∑ _l : Fin r, (B.card+B.card) := by simp; ring
  unfold g
  rw [he,← sum_add_distrib]
  apply sum_le_sum
  intro l _
  have := nu_inc (row x l) A B
  have := nu_inc (col x l) A B
  omega
end

theorem nu_mono (v : I → Addr h) (hs : A ⊆ B) : nullity v A ≤ nullity v B := by
  have he := nu_super v A (B \ A)
  rw [union_sdiff_of_subset hs,show A ∩ (B \ A) = ∅ by ext; simp] at he
  have e : nullity v ∅ = 0 := by simp [nullity]
  omega

theorem g_mono (x : Labels I t r) (hs : A ⊆ B) : g x A ≤ g x B :=
  sum_le_sum fun l _ => Nat.add_le_add (nu_mono (row x l) hs) (nu_mono (col x l) hs)

theorem g_empty (x : Labels I t r) : g x ∅ = 0 := by simp [g,nullity]

end Ramsey.Exposure
