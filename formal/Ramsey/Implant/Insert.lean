module
public import Ramsey.Implant.Anchors
public import Ramsey.Spectrum.Star

/-! # Reinsert the anchors through all lower-dimensional links -/

@[expose] public section
noncomputable section
open scoped Classical BigOperators
open Finset Function
namespace Ramsey.Implant

variable {ι X F : Type} [DecidableEq ι] [Field F]
    {g h : BitsGraph (ι × X)} {S T J V W : Finset ι} {i : ι} {z : X}
    {U : Submodule F (X → F)} {r : ℕ}

def Through (U : Submodule F (X → F)) (g : BitsGraph (ι × X)) (r : ℕ) :=
  ∀ S : Finset ι, S.card ≤ r → Regular U (graph g) S

variable [Fintype X]

theorem reinsert (hc : complete g J z)
    (h : ∀ V ⊆ J, ∀ S : Finset ι, Disjoint S V → S.card + V.card ≤ r →
      Regular U (stage g J z V ∅) S) : Through U g r := by
  have build (W : Finset ι) (hw : W ⊆ J) (V : Finset ι) (hv : V ⊆ J) (hd : Disjoint W V)
      (S : Finset ι) (hs : Disjoint S V) (hr : S.card + V.card ≤ r) :
      Regular U (stage g J z V W) S := by
    induction W using Finset.induction_on generalizing V S with
    | empty => exact h V hv S hs hr
    | @insert i W _ ih =>
      obtain ⟨hi,hw⟩ := insert_subset_iff.mp hw
      obtain ⟨hiv,hd⟩ := disjoint_insert_left.mp hd
      have core := ih hw V hv hd S hs hr
      by_cases hit : i ∈ S
      · apply extend (i:=i) core (fun _ => enlarge) (fun _ => old (.inl (notMem_erase _ _)))
        intro v
        by_cases he : v = z
        · subst v
          have hc' := pin (W:=W) hc hi hv hiv hit
          have hW : i ∉ W := by assumption
          have h' := ih hw (insert i V) (insert_subset hi hv)
            (disjoint_insert_right.mpr ⟨hW,hd⟩) (S.erase i)
            (disjoint_insert_right.mpr ⟨notMem_erase _ _,disjoint_of_subset_left
              (erase_subset _ _) hs⟩)
            (by rw [card_insert_of_notMem hiv]; have := card_erase_add_one hit; omega)
          refine ⟨_,_,⟨Subset.refl _,fun x hx => (hc' x hx).mpr,?_⟩,h'⟩
          intro j hj x hx hx'
          have hh : i ∈ S.erase j := mem_erase.mpr ⟨(mem_erase.mp hj).1.symm,hit⟩
          rw [erase_right_comm]
          exact (pin hc hi hv hiv hh x hx).mp hx'
        refine ⟨_,_,⟨erase_subset _ _,fun _ _ => enlarge,?_⟩,core⟩
        exact fun _ _ _ hx => old (.inr (hx ▸ he))
      apply regular_at _ core
      intro T hT x
      exact ⟨enlarge,old (.inl (fun hm => hit (hT hm)))⟩
  intro S hS
  apply regular_at _ (build J (Subset.refl _) ∅ (empty_subset _) (by simp) S
    (by simp) (by simpa))
  intro T _ x
  refine ⟨fun h => h.1,fun hx => ⟨hx,?_⟩⟩
  intro i _
  exact ⟨if hi : i ∈ J then .inr hi else .inl (fun h => hi h.1),by simp [links]⟩

theorem single {A : Set X} (hi : i ∉ J)
    (h : ∀ x, links g J z i x ↔ x ∈ A) (ha : Spectrum.Determines U A) :
    Regular U (stage g J z J ∅) {i} := by
  intro j hj D hd
  obtain rfl := mem_singleton.mp hj
  refine Spectrum.detect_from ha (fun hh => notMem_erase _ _ (hd hh)) ?_
  intro x _ v hv
  refine ⟨(clique _).mpr (by simp),?_⟩
  intro l hl
  rw [mem_singleton.mp hl,update_self]
  exact ⟨.inl (fun he => hi he.1),(h v).mpr hv⟩

end Ramsey.Implant
