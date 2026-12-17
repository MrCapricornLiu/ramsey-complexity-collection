module
public import Ramsey.CellDag.RankGoal

/-! # Full rank, interpolation and the puncturing gap -/

@[expose] public section
noncomputable section
open Function Finset Filter Module
open scoped Classical BigOperators

namespace Ramsey.CellRank
open Parity CellTree CellBasis CellDag

variable {n d : ℕ} {S T : Finset (Vert n)}

theorem rk_range (d : ℕ) (T : Finset (Vert n)) :
    rk d T = Set.finrank K (Set.range (fun x : T => evalAt d x.val)) := by
  rw [rk,dim,Set.image_eq_range]
  rfl

theorem rk_le_card (d : ℕ) (T : Finset (Vert n)) : rk d T ≤ T.card := by
  rw [rk_range]
  exact (finrank_range_le_card _).trans_eq (Fintype.card_coe _)

theorem full_iff_independent :
    rk d T = T.card ↔ LinearIndependent K (fun x : T => evalAt d x.val) := by
  rw [linearIndependent_iff_card_eq_finrank_span,rk_range,Fintype.card_coe,eq_comm]

theorem full : rk d T = T.card ↔ Interp d T := by
  rw [full_iff_independent]
  constructor
  · intro hi x hx
    obtain ⟨z,hz⟩ := interpolate hi ⟨x,hx⟩
    refine ⟨z.val,z.property,?_⟩
    intro y hy
    have h := hz ⟨y,hy⟩
    simp only [Subtype.mk.injEq] at h
    exact h
  · intro hi
    apply independent_of_tests _ (fun _ => 0)
    intro x
    obtain ⟨p,hp,h⟩ := hi _ x.property
    refine ⟨⟨p,hp⟩,?_,?_⟩
    · exact (h _ x.property).trans (ite_eq_left rfl)
    · intro y _ hn
      exact (h _ y.property).trans (ite_eq_right fun e => hn (Subtype.ext e))

theorem rk_mono (h : T ⊆ S) : rk d T ≤ rk d S := dim_mono K (evalAt d) h

theorem rk_union (d : ℕ) (S T : Finset (Vert n)) :
    rk d (S ∪ T) ≤ rk d S + rk d T :=
  (Nat.le_add_right _ _).trans (dim_submodular K (evalAt d) S T)

theorem rk_growth (d : ℕ) (h : T ⊆ S) : rk d S ≤ rk d T + (S \ T).card := by
  have e : T ∪ (S \ T) = S := by
    ext x
    simp
    grind
  exact ((congrArg (rk d) e).symm.le.trans (rk_union d _ _)).trans
    (Nat.add_le_add_left (rk_le_card d _) _)

def gap (d : ℕ) (T : Finset (Vert n)) := T.card - rk d T

theorem gap_le_card (d : ℕ) (T : Finset (Vert n)) : gap d T ≤ T.card := Nat.sub_le _ _

theorem gap_zero : gap d T = 0 ↔ Interp d T := by
  have := rk_le_card d T
  rw [← full,gap]
  omega

theorem gap_mono (h : T ⊆ S) : gap d T ≤ gap d S := by
  have hr := rk_growth d h
  have hc := card_sdiff_add_card_eq_card h
  unfold gap
  omega

theorem gap_diff (d : ℕ) (S T : Finset (Vert n)) :
    gap d S ≤ gap d T + (S \ T).card := by
  have h₁ : gap d (S ∩ T) ≤ gap d T := gap_mono inter_subset_right
  have h₂ : rk d (S ∩ T) ≤ rk d S := rk_mono inter_subset_left
  have hc := card_sdiff_add_card_inter S T
  unfold gap at *
  omega

theorem gap_insert (d : ℕ) (x : Vert n) (S : Finset (Vert n)) :
    gap d (insert x S) ≤ gap d S + 1 := by
  have h₁ : rk d S ≤ rk d (insert x S) := rk_mono (subset_insert _ _)
  have h₂ := card_insert_le x S
  unfold gap
  omega

theorem gap_flip (d : ℕ) (x : Vert n) (S T : Finset (Vert n))
    (h : ∀ y, y ≠ x → (y ∈ S ↔ y ∈ T)) :
    gap d S ≤ gap d T + 1 := by
  have hs : S ⊆ insert x T := by
    intro y hy
    by_cases he : y = x
    · exact mem_insert.mpr (.inl he)
    · exact mem_insert_of_mem ((h y he).mp hy)
  exact (gap_mono hs).trans (gap_insert d x T)

end Ramsey.CellRank
