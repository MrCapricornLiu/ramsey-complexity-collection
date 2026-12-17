module
public import Ramsey.Spectrum.Layout
public import Ramsey.Palette.Ball

/-! # Testing arbitrary sparse rows by changing the Hamming ball

Keep all points of weight at most l except some points at level l.
The only degree-at-most-l words vanishing on what remains are linear
combinations of the corresponding monomials. For each prescribed row
add the union of its columns. Evaluating the word here gives the row sum.
-/

@[expose] public section
noncomputable section
open scoped Classical
open Finset
namespace Ramsey.Spectrum

def pt {b : ℕ} (S : Finset (Fin b)) : Vert b := fun i => decide (i ∈ S)

theorem bit_at {b : ℕ} (F : Type) [Field F] (A S : Finset (Fin b)) :
    bitMon F A (pt S) = if A ⊆ S then 1 else 0 := by
  by_cases h : A ⊆ S
  · rw [ite_eq_left_iff.mpr (by simp [h])]
    exact prod_eq_one fun i hi => by simp [pt,h hi]
  rw [ite_eq_right_iff.mpr (by simp [h])]
  obtain ⟨i,hi,hx⟩ := not_subset.mp h
  exact prod_eq_zero hi (by simp [pt,hx])

namespace Layout
variable {I F : Type} [Fintype I] [Field F] {b l : ℕ} {E : Finset I → Prop}
  (L : Layout b l E)

def kept : Set (Vert b) :=
  {x | ∃ S : Finset (Fin b), x = pt S ∧ S.card ≤ l ∧ ∀ i, S ≠ L.cell i}

def inputs : Set (Vert b) :=
  L.kept ∪ {x | ∃ T, E T ∧ x = pt (T.biUnion L.cell)}

def word (f : I → F) : Vert b → F :=
  ∑ i, f i • bitMon F (L.cell i)

theorem degree (f : I → F) : L.word f ∈ rm F l :=
  Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _
    (Submodule.subset_span ⟨_,(L.size i).le,rfl⟩)

theorem evaluate (f : I → F) (S : Finset (Fin b)) :
    L.word f (pt S) = ∑ i ∈ univ.filter (fun i => L.cell i ⊆ S), f i := by
  simp [word,Finset.sum_apply,bit_at,sum_filter]

theorem at_cell (f : I → F) (j : I) : L.word f (pt (L.cell j)) = f j := by
  have eq : univ.filter (fun i => L.cell i ⊆ L.cell j) = {j} := by
    ext i
    simp only [mem_filter,mem_univ,true_and,mem_singleton]
    exact ⟨fun h => L.inj (eq_of_subset_of_card_le h (by rw [L.size,L.size])),
      fun h => by rw [h]⟩
  rw [L.evaluate,eq,sum_singleton]

theorem at_row (f : I → F) (T : Finset I) (ht : E T) :
    L.word f (pt (T.biUnion L.cell)) = ∑ i ∈ T, f i := by
  have eq : univ.filter (fun i => L.cell i ⊆ T.biUnion L.cell) = T := by
    ext i
    simp only [mem_filter,mem_univ,true_and]
    exact ⟨L.exactRow T ht i,fun hi _ hz => mem_biUnion.mpr ⟨i,hi,hz⟩⟩
  rw [L.evaluate,eq]

theorem at_kept (f : I → F) (x : Vert b) (hx : x ∈ L.kept) : L.word f x = 0 := by
  obtain ⟨S,rfl,hs,hn⟩ := hx
  rw [L.evaluate]
  apply sum_eq_zero
  intro i hi
  exact False.elim (hn i (eq_of_subset_of_card_le (mem_filter.mp hi).2
    (hs.trans (L.size i).ge)).symm)

/-- The low-degree function is determined by its values on the deleted cells
if all other points of the ball are zeros. -/
theorem reconstruct {f : Vert b → F} (hd : f ∈ rm F l)
    (hk : ∀ x ∈ L.kept, f x = 0) :
    f = L.word (fun i => f (pt (L.cell i))) := by
  let c := fun i => f (pt (L.cell i))
  apply sub_eq_zero.mp
  refine Palette.rm_ball ((rm F l).sub_mem hd (L.degree c)) (fun _ => false) ?_
  intro x hx
  let S := univ.filter (fun i => false ≠ x i)
  have eq : x = pt S := by
    funext i
    cases h : x i <;> simp [pt,S,h]
  rw [Pi.sub_apply,sub_eq_zero]
  by_cases h : ∃ i, S = L.cell i
  · obtain ⟨i,hi⟩ := h
    rw [eq,hi,L.at_cell]
  have hm : x ∈ L.kept := ⟨S,eq,hx,fun i hi => h ⟨i,hi⟩⟩
  exact (hk x hm).trans (L.at_kept c x hm).symm

theorem criterion : Determines (rm F l) L.inputs ↔ TrivialKernel E F := by
  constructor
  · intro h f hf
    have eq : L.word f = 0 := by
      apply h _ (L.degree f)
      intro x hx
      rcases hx with h | ⟨T,ht,rfl⟩
      · exact L.at_kept _ _ h
      exact (L.at_row f T ht).trans (hf T ht)
    funext i
    exact (L.at_cell f i).symm.trans (congrFun eq _)
  intro h f hd hf
  let c := fun i => f (pt (L.cell i))
  have eq : f = L.word c := L.reconstruct hd (fun x hx => hf x (Or.inl hx))
  have hz : c = 0 := by
    apply h
    intro T ht
    rw [← L.at_row c T ht,← eq]
    exact hf _ (Or.inr ⟨T,ht,rfl⟩)
  rw [eq,hz]
  simp [word]

end Layout
end Ramsey.Spectrum
