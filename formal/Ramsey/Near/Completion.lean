module
public import Ramsey.Near.Challenge

/-! # Completing a prescribed subset of columns

When no coordinate is a coloop, adjoining a basis from the complement
puts every original coordinate on a dependence supported inside the
enlarged set. The auxiliary coordinates need no such guarantee.
-/

@[expose] public section
noncomputable section
open scoped Classical
open Module Submodule Finset
namespace Ramsey.Near
open Parity (K)

variable {Z Y : Type} [AddCommGroup Y] [Module K Y] [FiniteDimensional K Y]

/-- Pull a basis back along the indexing map. -/
theorem pull (p : Z → Y) (S : Set Z) :
    ∃ E : Finset Z, (↑E : Set Z) ⊆ S ∧ E.card ≤ finrank K Y ∧
      ∀ w ∈ S, p w ∈ span K (p '' (↑E : Set Z)) := by
  obtain ⟨T,hT,hc,he,_⟩ := exists_finset_span_eq_linearIndepOn K (p '' S)
  have h (i : T) : ∃ w ∈ S, p w = i.val := hT i.property
  choose f hf hf' using h
  refine ⟨T.attach.image f,?_,?_,?_⟩
  · intro w hw
    obtain ⟨i,_,rfl⟩ := mem_image.mp hw
    exact hf i
  · exact card_image_le.trans ((card_attach.trans hc).le.trans (finrank_le _))
  intro w hw
  have hT' : (↑T : Set Y) ⊆ p '' (↑(T.attach.image f) : Set Z) := by
    intro v hv
    let i : T := ⟨v,hv⟩
    exact ⟨_,mem_image_of_mem f (mem_attach _ i),hf' i⟩
  apply span_mono hT'
  rw [he]
  exact subset_span ⟨w,hw,rfl⟩

variable [Fintype Z]

omit [FiniteDimensional K Y] in
theorem relation {p : Z → Y} {S : Set Z} {y : Y}
    (h : y ∈ span K (p '' S)) :
    ∃ c : Z → K, (∀ x, c x ≠ 0 → x ∈ S) ∧ ∑ x, c x • p x = y := by
  refine Submodule.span_induction
    (p:=fun y _ => ∃ c : Z → K, (∀ x, c x ≠ 0 → x ∈ S) ∧ ∑ x, c x • p x = y)
    ?_ ?_ ?_ ?_ h
  · rintro _ ⟨w,hw,rfl⟩
    refine ⟨Pi.single w 1,fun x hx => ?_,by simp [Pi.single_apply,ite_smul]⟩
    by_contra hn
    exact hx (Pi.single_eq_of_ne (fun e : x = w => hn (e.symm ▸ hw)) _)
  · exact ⟨0,by simp⟩
  · rintro _ _ _ _ ⟨a,ha,rfl⟩ ⟨b,hb,rfl⟩
    refine ⟨a+b,fun x hx => ?_,by simp [add_smul,sum_add_distrib]⟩
    by_contra hn
    exact hx (by simp [not_ne_iff.mp (mt (ha x) hn),not_ne_iff.mp (mt (hb x) hn)])
  · rintro r _ _ ⟨a,ha,rfl⟩
    refine ⟨r • a,fun x hx => ha x (fun he => hx (by simp [he])),?_⟩
    simp [mul_smul,Finset.smul_sum]

theorem complete (p : Z → Y)
    (h : ∀ z, p z ∈ span K (p '' {w | w ≠ z})) (U : Set Z) :
    ∃ E : Finset Z, E.card ≤ finrank K Y ∧
      ∀ z ∈ U, ∃ b : Z → K, b z = 1 ∧
        (∀ w, b w ≠ 0 → w ∈ U ∨ w ∈ E) ∧ ∑ w, b w • p w = 0 := by
  obtain ⟨E,hE,hc,he⟩ := pull p Uᶜ
  refine ⟨E,hc,?_⟩
  intro z hz
  let S := {w | w ≠ z ∧ (w ∈ U ∨ w ∈ E)}
  have hl : span K (p '' {w | w ≠ z}) ≤ span K (p '' S) := by
    apply span_le.mpr
    rintro _ ⟨w,hw,rfl⟩
    by_cases hw' : w ∈ U
    · exact subset_span ⟨w,⟨hw,.inl hw'⟩,rfl⟩
    refine span_mono (Set.image_mono ?_) (he w hw')
    exact fun t ht => ⟨fun e => hE ht (e.symm ▸ hz),.inr ht⟩
  obtain ⟨c,hc',he'⟩ := relation (hl (h z))
  have hz' : c z = 0 := by by_contra hn; exact (hc' z hn).1 rfl
  refine ⟨Pi.single z 1 - c,by simp [hz'],?_,?_⟩
  · intro w hw
    by_cases hw' : w = z
    · exact .inl (hw'.symm ▸ hz)
    exact (hc' w (by simpa [Pi.single_eq_of_ne hw'] using hw)).2
  simp only [Pi.sub_apply,sub_smul,sum_sub_distrib,he']
  simp [Pi.single_apply,ite_smul]

end Ramsey.Near
