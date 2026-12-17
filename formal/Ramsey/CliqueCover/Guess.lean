module
public import Ramsey.CliqueCover.Table

/-! # Turning a short list of missed columns into the other prediction -/

@[expose] public section
noncomputable section
open Function Finset Filter
open scoped Classical BigOperators

namespace Ramsey.CliqueCover

variable {M m s : ℕ}

/-- Assign distinct coordinates to the columns on the list. At each such
coordinate the prediction is the corresponding symbol of its own column. -/
theorem guess (hms : m ≤ s) (S : Finset (Col M m)) (hs : S.card ≤ m)
    (y : Fin s → Fin M) :
    ∃ w : Fin s → Fin M, ∀ i ∈ S, ∃ j : Fin m, i j = w (Fin.castLE hms j) := by
  have hc : Fintype.card S ≤ Fintype.card (Fin m) := by simpa using hs
  obtain ⟨e⟩ := Embedding.nonempty_of_card_le hc
  let slot : S → Fin s := fun i => Fin.castLE hms (e i)
  let entry : S → Fin M := fun i => i.val (e i)
  have hinj : Injective slot := (Fin.castLE_injective hms).comp e.injective
  refine ⟨extend slot entry y,?_⟩
  intro i hi
  exact ⟨e ⟨i,hi⟩,(hinj.extend_apply entry y ⟨i,hi⟩).symm⟩

theorem cover_of_table (hms : m ≤ s) (T : Table (Col M m) M s)
    (ht : ∀ y, (missed T y).card ≤ m) : CliqueLift.Cover M s := by
  choose f hf using fun y => guess hms (missed T y) (ht y) y
  let key (x : Fin s → Fin M) : Col M m := fun j => x (Fin.castLE hms j)
  let g (x : Fin s → Fin M) (j : Fin s) := T j (key x)
  refine ⟨f,g,?_⟩
  intro x y
  by_cases h : key x ∈ missed T y
  · obtain ⟨j,hj⟩ := hf y (key x) h
    exact ⟨Fin.castLE hms j,.inl hj⟩
  · rw [mem_missed] at h
    push Not at h
    obtain ⟨j,hj⟩ := h
    exact ⟨j,.inr hj.symm⟩

theorem cover_of_bound (hM : 2 ≤ M)
    (hp : (M:ℝ) * (1 - 1 / (M:ℝ))^(m+1) ≤ 1 / M) :
    CliqueLift.Cover M (rows m) := by
  obtain ⟨T,hT⟩ := exists_table hM hp
  exact cover_of_table ((Nat.le_mul_of_pos_right m (Nat.succ_pos m)).trans
    (Nat.le_succ _)) T hT

end Ramsey.CliqueCover
