module
public import Ramsey.Spectrum.Size

/-! # One test row per removed monomial suffices -/

@[expose] public section
noncomputable section
open scoped Classical BigOperators
open Finset Function
namespace Ramsey.Spectrum

variable {D : Finset ℕ} {h n l : ℕ}

def instruction (d : ℕ) : Wire h → Finset (Wire h)
  | none => {u 0}
  | some (c,i) =>
    if c = 0 then Fin.lastCases (motive := fun _ => Finset (Wire h)) {u (Fin.last h)}
      (step d) i
    else if c = 1 then {a i,u i} else {b i,u i}

theorem instruction_range {d : ℕ} {R : Finset (Wire h)} (hr : Row d R) :
    ∃ j, instruction d j = R := by
  rcases hr with rfl|rfl|⟨i,rfl⟩|⟨i,rfl⟩|⟨i,rfl⟩
  · exact ⟨none,rfl⟩
  · exact ⟨u (Fin.last h),by simp [instruction,u]⟩
  · exact ⟨a i,by simp [instruction,a]⟩
  · exact ⟨b i,by simp [instruction,b]⟩
  · exact ⟨u i.castSucc,by simp [instruction,u]⟩

theorem input_size (L : Layout n l (Allowed D h)) :
    L.inputs.toFinset.card ≤ dim n l := by
  let C := univ.image L.cell
  let K := ball n l \ C
  let out := fun i : Index D h => pt ((tag i.1 (instruction i.1.val i.2)).biUnion L.cell)
  have hc : C ⊆ ball n l := by
    intro s hs
    obtain ⟨i,_,rfl⟩ := mem_image.mp hs
    exact mem_filter.mpr ⟨mem_univ _,(L.size i).le⟩
  have hd : L.inputs.toFinset ⊆ K.image pt ∪ univ.image out := by
    intro x hx
    rcases Set.mem_toFinset.mp hx with ⟨S,rfl,hs,hn⟩|⟨T,⟨d,R,hr,rfl⟩,rfl⟩
    · apply mem_union_left
      refine mem_image.mpr ⟨S,mem_sdiff.mpr ⟨mem_filter.mpr ⟨mem_univ _,hs⟩,?_⟩,rfl⟩
      intro h'
      obtain ⟨i,_,hi⟩ := mem_image.mp h'
      exact hn i hi.symm
    obtain ⟨j,rfl⟩ := instruction_range hr
    exact mem_union_right _ (mem_image.mpr ⟨(d,j),mem_univ _,rfl⟩)
  have hC : C.card = (univ : Finset (Index D h)).card := card_image_of_injective _ L.inj
  apply (card_le_card hd).trans
  apply ((card_union_le _ _).trans (Nat.add_le_add card_image_le card_image_le)).trans
  rw [← hC,← card_ball]
  exact (card_sdiff_add_card_eq_card hc).le

theorem square_solution : SquareGoal := by
  intro n l D hd
  obtain ⟨g,w,s,r,h,hb,rfl,hr,_,hs,hw,hl⟩ := hd
  obtain ⟨L⟩ := exists_layout hb hr hs hw
  have he (F : Type) [Field F] :
      Determines (rm F (s+r)) (L.inputs.toFinset : Set (Vert n)) ↔
        ∀ d ∈ D, (d:F) ≠ 0 := by
    rw [Set.coe_toFinset]
    exact L.criterion.trans (arithmetic hl)
  have hQ := (he ℚ).mpr (fun d hd => Nat.cast_ne_zero.mpr (hl _ hd).1.ne')
  exact ⟨_,le_antisymm (input_size L) (min_card hQ),fun F _ => he F⟩

end Ramsey.Spectrum
