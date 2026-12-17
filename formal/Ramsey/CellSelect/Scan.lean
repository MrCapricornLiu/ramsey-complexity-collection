module
public import Ramsey.CellSelect.Centres

/-! # Postponing the enumeration of severe centres -/

@[expose] public section
noncomputable section
open scoped Classical BigOperators
open Function Finset Filter
namespace Ramsey.CellSelect
open BinaryRamsey CellTree CellDag

variable {m n w : ℕ} {g : RG m} {L : Rows g n} {R : Finset (Position m)}
  {J : Bool → Finset (Vert m)} {S : Set (Assignment m)}

/-- Three local tests for a vertex name. -/
def tier (g : RG m) (c : Bool) (a : Option Bool) (z : Vert m) : Prop :=
  match a with
  | none => Density (CellDag.half m) 81 100 (neighbours g c z)
  | some false => z ∈ exceptions g c 81 ∧ Density (CellDag.half m) 65 100 (neighbours g c z)
  | some true => z ∈ exceptions g c 65

theorem has_tier (g : RG m) (c : Bool) (z : Vert m) :
    ∃ a ∈ (univ : Finset (Option Bool)), tier g c a z := by
  by_cases h : Density (CellDag.half m) 81 100 (neighbours g c z)
  · exact ⟨none,mem_univ _,h⟩
  by_cases h' : Density (CellDag.half m) 65 100 (neighbours g c z)
  · exact ⟨some false,mem_univ _,mem_filter.mpr ⟨mem_univ _,h⟩,h'⟩
  exact ⟨some true,mem_univ _,mem_filter.mpr ⟨mem_univ _,h'⟩⟩

/-- A is the set of positions still to inspect. At each position we either
stop with a single centre, or record that its name lies on the severe list.
Only when the entire tuple is severe do we enumerate these names. -/
theorem Setup.scan (h : Setup L R J w) (c : Bool) (A : Finset (Position m))
    (ha : A ⊆ R) (hs : Closed S) (hc : ∀ x ∈ S, x none = c)
    (he : ∀ x ∈ S, ∀ i ∈ R, i ∉ A → atName i x ∈ exceptions g c 65) :
    Solve L S (scanCost m w A.card) := by
  induction A using Finset.induction_on generalizing S with
  | empty =>
    have H := h.tuple c R (Subset.refl _) hs hc
      (fun x hx i hi => he x hx i hi (notMem_empty _)) (fun _ _ => false)
      (fun _ _ _ hi hn => (hn hi).elim)
    rw [h.size] at H
    exact H.more (enumerate_le_scan m w)
  | @insert i A hi ih =>
    obtain ⟨hir,har⟩ := insert_subset_iff.mp ha
    rw [card_insert_of_notMem hi]
    apply Solve.more _ (scan_step m w A.card)
    have ht : (univ : Finset (Option Bool)).card = 3 := by simp
    rw [← ht]
    apply fixed_price h.pos h.free hs h.halves i univ (tier g c) (fun _ _ => has_tier g c _)
    intro a _ D hds hD hz
    have hd (x) (hx : x ∈ D) : x none = c := hc x (hds hx)
    rcases a with _ | (_|_)
    · have H := h.single c i hir 1 (.inl rfl) univ hD hd (fun _ _ => mem_univ _) hz
      rw [show (univ : Finset (Vert m)).card = 2^m by simp [Vert]] at H
      exact H.more (normal_cost m w A.card)
    · have H := h.single c i hir 2 (.inr rfl) (exceptions g c 81) hD hd
        (fun x hx => (hz x hx).1) (fun x hx => (hz x hx).2)
      apply H.more
      exact (Nat.add_le_add_right
        (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (h.good.moderate c))) _).trans
          (medium_cost m w A.card)
    · apply ih har hD hd
      intro x hx j hj hj'
      by_cases hji : j = i
      · subst j
        exact hz x hx
      exact he x (hds hx) j hj (fun e => (mem_insert.mp e).elim hji hj')

end Ramsey.CellSelect
