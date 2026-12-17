module
public import Ramsey.ReserveJanson.Index

/-! # Counting the clauses used by the two selectors -/

@[expose] public section
noncomputable section
open Finset Function BinaryRamsey
open scoped Classical BigOperators
namespace Ramsey.ReserveJanson

variable {m : ℕ} {g : RG m} {U : Finset (ClauseIndex m)}

def selected (g : RG m) (U : Finset (ClauseIndex m)) (c : Bool) :
    Forbidden (3*m) (Vertex m) :=
  fun i j u v => edge g u v ≠ c ∧ ∃ h : i < j, (⟨(i,j), h⟩, u, v) ∈ U

theorem selector_opposite (c : Bool) : Opposite (edge g) c (selected g U c) := by
  intro i j _ u v _ h
  exact h.1

theorem selector_covers (h : AllAssignments g U) (c : Bool) : Covers (selected g U c) := by
  intro x hx
  obtain ⟨⟨⟨⟨i,j⟩, hij⟩, u, v⟩, ht, hu, hv, hbad⟩ := h c x
  change x i = u at hu
  change x j = v at hv
  subst u v
  exact ⟨i,j,hij,hbad.resolve_left (hx.ne hij.ne),hij,ht⟩

theorem selector_volume (g : RG m) (U : Finset (ClauseIndex m)) (c : Bool) :
    volume (selected g U c) =
      ∑ t : ClauseIndex m, flag (t.2.1 ≠ t.2.2 ∧ edge g t.2.1 t.2.2 ≠ c ∧ t ∈ U) := by
  unfold volume
  rw [Fintype.sum_prod_type (fun t : ClauseIndex m =>
    flag (t.2.1 ≠ t.2.2 ∧ edge g t.2.1 t.2.2 ≠ c ∧ t ∈ U))]
  apply sum_congr rfl
  rintro ⟨⟨i,j⟩,hij⟩ _
  apply sum_congr rfl
  rintro ⟨u,v⟩ _
  simp [selected, hij]

theorem selector_total (g : RG m) (U : Finset (ClauseIndex m)) :
    volume (selected g U false) + volume (selected g U true) ≤ (U.card : ℝ) := by
  rw [selector_volume, selector_volume, ← sum_add_distrib]
  have hsum : (∑ t : ClauseIndex m, flag (t ∈ U)) = (U.card : ℝ) := by
    rw [← sum_subset (subset_univ U) (f := fun t => flag (t ∈ U))
      (fun i _ hi => by simp [flag,hi])]
    simpa using sum_congr (s₁ := U) rfl
      (show ∀ i ∈ U, flag (i ∈ U) = 1 from fun i hi => by simp [flag,hi])
  rw [← hsum]
  apply sum_le_sum
  intro t _
  by_cases ht : t ∈ U
  · by_cases h : t.2.1 ≠ t.2.2
    · cases edge g t.2.1 t.2.2 <;> simp [flag,ht,h]
    · simp [flag,ht,h]
  · simp [flag,ht]

theorem index_lower : IndexLowerGoal := by
  intro m u ε g h hu
  obtain ⟨U, rfl, hc⟩ := in_core_iff.mp hu
  have h₁ (c : Bool) : (1 - ε) * (m : ℝ)^2 * ((2 : ℝ)^m)^2 < volume (selected g U c) :=
    lt_of_not_ge fun h' => h ⟨c, _, selector_opposite c, selector_covers hc c, h'⟩
  linarith only [h₁ true, h₁ false, selector_total g U]

end Ramsey.ReserveJanson
