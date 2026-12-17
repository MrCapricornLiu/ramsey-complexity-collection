module
public import Ramsey.Redundant.Rows

/-! # Assignments certifying the unique unsatisfiable core -/

@[expose] public section
noncomputable section
open scoped Classical
open Module Submodule Finset
namespace Ramsey.Redundant
open Critical
open Parity (K Func Space Point ProductProof V)

variable {n : ℕ}

private theorem witness (a b : Bool) (v : Point (Fin n)) (row : Idx n)
    (he : ¬ (a = false ∧ b = false))
    (hp : ∀ i, b = false → v i = true → Sum.inl (Sum.inl i) = row)
    (hr : ∀ i, a = true → b = true → Single v i → Sum.inl (Sum.inr i) = row)
    (hd : a = false → b = true → Sum.inr (Sum.inl false) = row)
    (ht : Nil v → Sum.inr (Sum.inl true) = row)
    (hf : ∀ p, a = true → First v p → Sum.inr (Sum.inr p) = row) :
    ∃ x, failure (extra n) x = 0 ∧ ∀ j, failure (base n j) x ≠ 0 → j = row := by
  refine ⟨pt a b v,not_ne_iff.mp (mt (C_iff _).mp he),?_⟩
  rintro ((i|i)|((_ | _)|p)) hx
  · exact (P_iff _ _ |>.mp hx).elim (hp i)
  · obtain ⟨h1,h2,h3⟩ := (R_iff _ _).mp hx
    exact hr i h1 h2 h3
  · exact ((D_iff _).mp hx).elim hd
  · exact ht ((T_iff _).mp hx)
  exact ((E_iff _ _).mp hx).elim (hf p)

theorem unique (i₀ : Fin n) : UniqueCore (base n) (extra n) := by
  apply of_private (base_cover _)
  rintro ((i|i)|((_ | _)|p))
  · apply witness true false (once i) <;> simp [-Subtype.forall,-Prod.forall]
    · exact fun j h => (single_once i j).mp h
    · exact (single_once i).nonempty
    exact fun p hf => (hf.multiple i) (single_once i)
  · apply witness true true (once i) <;> simp [-Subtype.forall,-Prod.forall]
    · exact fun _ h => h.unique (single_once i)
    · exact (single_once i).nonempty
    exact fun p hf => (hf.multiple i) (single_once i)
  · apply witness false true (once i₀) <;> simp [-Subtype.forall,-Prod.forall]
    exact (single_once i₀).nonempty
  · apply witness true true (fun _ => false) <;> simp [-Subtype.forall,-Prod.forall]
    · exact fun _ h => Bool.false_ne_true h.at_self
    exact fun _ h => Bool.false_ne_true h.1
  apply witness true true (twice p) <;> simp [-Subtype.forall,-Prod.forall]
  · exact (first_twice p).multiple
  · exact (first_twice p).nonempty
  exact fun _ h => h.unique (first_twice p)

end Ramsey.Redundant
