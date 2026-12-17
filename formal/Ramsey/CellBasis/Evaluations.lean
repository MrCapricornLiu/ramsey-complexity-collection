module
public import Ramsey.CellBasis.Hall
public import Ramsey.CellBasis.Literal
public import Ramsey.CellBasis.Dual

/-! # Independent representatives of Reed–Muller evaluations -/

@[expose] public section
noncomputable section
open Function Finset Filter Module
open scoped Classical BigOperators

namespace Ramsey.CellBasis
open Parity CellTree

variable {n d : ℕ}

abbrev Colour (n d : ℕ) := Fin (pieces n d)
abbrev Copies (n d : ℕ) := Colour n d → V (Fin n) d

/-- A candidate is the evaluation of the c-th polynomial at x. -/
def candidate (n d : ℕ) (e : Cube n × Colour n d) : Dual K (Copies n d) where
  toFun z := (z e.2).val e.1
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[simp] theorem candidate_apply (e : Cube n × Colour n d) (z : Copies n d) :
    candidate n d e z = (z e.2).val e.1 := rfl

/-- On a ball the tests in each colour have triangular evaluations.
Testing one colour leaves every other colour zero. -/
theorem independent_on_ball {A : Finset (Cube n × Colour n d)} (a : Cube n)
    (ha : ∀ e ∈ A, hammingDist a e.1 ≤ d) :
    LinearIndependent K (fun e : A => candidate n d e) := by
  apply independent_of_tests _ (fun e : A => hammingDist a e.val.1)
  intro e
  let p : V (Fin n) d := ⟨test a e.val.1,test_low (ha e.val e.property)⟩
  let z : Copies n d := fun c => if c = e.val.2 then p else 0
  refine ⟨z,?_,?_⟩
  · rw [candidate_apply]
    simp only [z,ite_true]
    exact test_self _ _
  · intro u hu hne
    rw [candidate_apply]
    by_cases h : u.val.2 = e.val.2
    · have hn : u.val.1 ≠ e.val.1 := fun e' => hne (Subtype.ext (Prod.ext e' h))
      simp only [z,ite_eq_left h]
      exact test_zero hu hn
    · simp [z,h]

theorem candidate_hall (n d : ℕ) : Hall K (candidate n d) univ := by
  intro S
  obtain ⟨a,ha⟩ := large_slice S d
  let A := slice S d a ×ˢ (univ : Finset (Colour n d))
  have hb : ∀ e ∈ A, hammingDist a e.1 ≤ d :=
    fun e he => (mem_filter.mp (mem_product.mp he).1).2
  have hsub : A ⊆ fibres univ S := by
    intro e he
    exact mem_fibres.mpr ⟨mem_univ _,(mem_filter.mp (mem_product.mp he).1).1⟩
  calc
    S.card ≤ (slice S d a).card * pieces n d := ha
    _ = A.card := by simp [A,Colour]
    _ = dim K (candidate n d) A := (dim_eq (independent_on_ball a hb)).symm
    _ ≤ _ := dim_mono K (candidate n d) hsub

theorem colour_exists (n d : ℕ) :
    ∃ c : Cube n → Colour n d, LinearIndependent K (fun x => candidate n d (x,c x)) := by
  obtain ⟨c,_,hi⟩ := (candidate_hall n d).representatives
  exact ⟨c,hi⟩

end Ramsey.CellBasis
