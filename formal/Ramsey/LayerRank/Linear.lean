module
public import Ramsey.Triangular.RankGoal

/-! # Rank, nullity, and the increase modulo a fixed set -/

@[expose] public section
noncomputable section
open scoped Classical BigOperators
open Function Finset Filter Module Submodule
open Ramsey.Guards Ramsey.Triangular

namespace Ramsey.LayerRank

variable {I : Type} {h : ℕ} {A B C : Finset I} {v w : I → Addr h}

def space (v : I → Addr h) (A : Finset I) : Plane h :=
  span K (v '' (A : Set I))

def rk (v : I → Addr h) (A : Finset I) : ℕ :=
  finrank K (space v A)

theorem nullity_eq (v : I → Addr h) (A : Finset I) : nullity v A = A.card - rk v A := rfl

theorem space_congr (hvw : ∀ i ∈ A, v i = w i) : space v A = space w A :=
  congrArg (span K) (Set.image_congr hvw)

theorem rk_congr (hvw : ∀ i ∈ A, v i = w i) : rk v A = rk w A := by
  unfold rk
  rw [space_congr hvw]

theorem nullity_congr (hvw : ∀ i ∈ A, v i = w i) : nullity v A = nullity w A := by
  rw [nullity_eq, nullity_eq, rk_congr hvw]

theorem space_mono (v : I → Addr h) (hAB : A ⊆ B) : space v A ≤ space v B :=
  span_mono (Set.image_mono (show (A : Set I) ⊆ B from hAB))

theorem rk_mono (v : I → Addr h) (hAB : A ⊆ B) : rk v A ≤ rk v B :=
  Submodule.finrank_mono (space_mono _ hAB)

theorem mem_space {i : I} (hi : i ∈ A) : v i ∈ space v A :=
  subset_span ⟨i,hi,rfl⟩

theorem rk_dim (v : I → Addr h) (A : Finset I) : rk v A ≤ h :=
  dim_le (space v A)

@[simp] theorem rk_empty (v : I → Addr h) : rk v ∅ = 0 := by
  unfold rk space
  rw [Finset.coe_empty, Set.image_empty, Submodule.span_empty]
  simp

theorem rk_card (v : I → Addr h) (A : Finset I) : rk v A ≤ A.card := by
  unfold rk space
  rw [← coe_image]
  exact (finrank_span_finset_le_card (R := K) _).trans card_image_le

theorem rk_nullity (v : I → Addr h) (A : Finset I) :
    rk v A + nullity v A = A.card := Nat.add_sub_of_le (rk_card v A)

variable [DecidableEq I]

theorem space_union (v : I → Addr h) (A B : Finset I) :
    space v (A ∪ B) = space v A ⊔ space v B := by
  unfold space
  rw [coe_union, Set.image_union, span_union]

theorem rk_union_le (v : I → Addr h) (A B : Finset I) :
    rk v (A ∪ B) ≤ rk v A + rk v B := by
  unfold rk
  rw [space_union]
  exact Nat.le.intro (Submodule.finrank_sup_add_finrank_inf_eq _ _)

theorem rk_union_card (v : I → Addr h) (A B : Finset I) :
    rk v (A ∪ B) ≤ rk v A + B.card :=
  (rk_union_le v A B).trans (Nat.add_le_add_left (rk_card v B) _)

/-- Enlarging the fixed subspace can only decrease the number of new dimensions. -/
theorem rk_diminish (v : I → Addr h) (A : Finset I) (hBC : B ⊆ C) :
    rk v (A ∪ C) + rk v B ≤ rk v (A ∪ B) + rk v C := by
  have he : space v (A ∪ C) = space v (A ∪ B) ⊔ space v C := by
    rw [← space_union, union_assoc, union_eq_right.mpr hBC]
  have h₁ : space v B ≤ space v (A ∪ B) ⊓ space v C :=
    le_inf (space_mono v subset_union_right) (space_mono v hBC)
  unfold rk
  rw [he, ← Submodule.finrank_sup_add_finrank_inf_eq (space v (A ∪ B)) (space v C)]
  exact Nat.add_le_add_left (Submodule.finrank_mono h₁) _

omit [DecidableEq I] in
theorem nullity_mono (v : I → Addr h) (hAB : A ⊆ B) : nullity v A ≤ nullity v B := by
  have hr := rk_union_card v A (B \ A)
  rw [union_sdiff_of_subset hAB] at hr
  have := card_sdiff_add_card_eq_card hAB
  simp only [nullity_eq]
  omega

theorem rk_insert_mem {i : I} (hi : v i ∈ space v A) :
    rk v (insert i A) = rk v A := by
  apply le_antisymm _ (rk_mono _ (subset_insert _ _))
  apply Submodule.finrank_mono
  refine span_le.mpr ?_
  rintro _ ⟨j,hj,rfl⟩
  rcases mem_insert.mp hj with rfl | hj
  · exact hi
  · exact mem_space hj

theorem rk_insert_notMem {i : I} (hi : v i ∉ space v A) :
    rk v (insert i A) = rk v A + 1 := by
  have hl : space v A < space v (insert i A) := by
    refine lt_of_le_not_ge (space_mono _ (subset_insert _ _)) ?_
    exact fun ht => hi (ht (mem_space (mem_insert_self _ _)))
  refine le_antisymm ?_ (Submodule.finrank_lt_finrank_of_lt hl)
  have he := rk_union_card v A {i}
  rwa [union_comm, singleton_union, card_singleton] at he

def gain (v : I → Addr h) (A C : Finset I) : ℕ := rk v (A ∪ C) - rk v C

@[simp] theorem gain_empty (v : I → Addr h) (C : Finset I) : gain v ∅ C = 0 := by
  simp [gain]

theorem gain_card (v : I → Addr h) (A C : Finset I) : gain v A C ≤ A.card := by
  have he := rk_union_card v C A
  rw [union_comm] at he
  unfold gain
  omega

theorem gain_rank (v : I → Addr h) (A C : Finset I) :
    gain v A C + rk v C = rk v (A ∪ C) :=
  Nat.sub_add_cancel (rk_mono v subset_union_right)

theorem gain_previous (v : I → Addr h) (A : Finset I) (hBC : B ⊆ C) :
    gain v A C + rk v B ≤ rk v (A ∪ B) := by
  have := rk_diminish v A hBC
  have := gain_rank v A C
  omega

end Ramsey.LayerRank
