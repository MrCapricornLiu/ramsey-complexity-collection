module
public import Ramsey.Palette.Characterization

/-! # Repair a local decomposition by slicing off the distinguished part -/

@[expose] public section
noncomputable section
open scoped Classical BigOperators
open Finset Function
namespace Ramsey.Implant

open Ramsey.Palette
variable {ι X F : Type} [DecidableEq ι] [Field F]
    {G H : Family ι X} {S T D : Finset ι} {i : ι} {U : Submodule F (X → F)}

def slice (F : Type) [Field F] (v : X) (u : X) : F := if u = v then 1 else 0

/-- A source test on T sees the same allowed assignments in this slice.
It may omit the distinguished part. -/
structure View (G H : Family ι X) (S T : Finset ι) (i : ι) (v : X) : Prop where
  covers : S.erase i ⊆ T
  whole : ∀ x, x i = v → H.K T x → G.K S x
  faces : ∀ j ∈ S.erase i, ∀ x, x i = v → G.K (S.erase j) x → H.K (T.erase j) x

theorem view_gate {v : X} (h : View G H S T i v) (hd : D ⊆ S.erase i) :
    splitSpace U H T D ≤ (splitSpace U G S D).comap (gate i (slice F v)) := by
  refine iSup₂_le fun j hj f hf => ?_
  change gate i (slice F v) f ∈ splitSpace U G S D
  apply (le_iSup₂_of_le j hj le_rfl :
    vanish F (G.K (S.erase j)) ⊓ low U j ≤ splitSpace U G S D)
  refine ⟨?_,gate_low _ (mem_erase.mp (hd hj)).1.symm hf.2⟩
  intro x hx
  by_cases he : x i = v
  · simp [gate_apply,hf.1 x (h.faces _ (hd hj) x he hx)]
  · simp [gate_apply,slice,he]

variable [Fintype X]

theorem transfer {v : X} (h : View G H S T i v) (hd : D ⊆ S.erase i)
    (hH : Regular U H T) {f : Arr ι X F} (hf : f ∈ vanish F (G.K S) ⊓ lows U D) :
    gate i (slice F v) f ∈ splitSpace U G S D := by
  let p := gate i (slice F v) f
  have hv : p ∈ vanish F (H.K T) := by
    intro x hx
    by_cases he : x i = v
    · simp [p,gate_apply,hf.1 x (h.whole x he hx)]
    · simp [p,gate_apply,slice,he]
  have hl : p ∈ lows U D := gate_lows _ (fun hi => notMem_erase _ _ (hd hi)) hf.2
  have hp : p ∈ splitSpace U H T D := (split_eq hH (hd.trans h.covers)) ▸
    (show p ∈ vanish F (H.K T) ⊓ lows U D from ⟨hv,hl⟩)
  have ht : gate i (slice F v) p ∈ splitSpace U G S D := view_gate h hd hp
  have he : gate i (slice F v) p = p := by
    ext x
    by_cases hh : x i = v <;> simp [p,gate_apply,slice,hh]
  rwa [he] at ht

theorem extend (hH : Regular U H S) (hsub : ∀ x, H.K S x → G.K S x)
    (he : ∀ x, G.K (S.erase i) x → H.K (S.erase i) x)
    (pieces : ∀ v : X, ∃ W T, View G W S T i v ∧ Regular U W T) :
    Regular U G S := by
  apply regular_of_split
  intro D hd
  apply le_antisymm _ (split_subset _ _ _ _)
  intro f hf
  have hh : f ∈ splitSpace U H S D := by
    rw [← split_eq hH hd]
    exact ⟨vanish_mono F hsub hf.1,hf.2⟩
  have cut : splitSpace U H S D ≤ splitSpace U G S D ⊔ lows U (D.erase i) := by
    refine iSup₂_le fun j hj => ?_
    by_cases hji : j = i
    · subst j
      exact (inf_le_inf (vanish_mono F he) le_rfl).trans
        ((le_iSup₂_of_le i hj le_rfl : vanish F (G.K (S.erase i)) ⊓ low U i ≤
          splitSpace U G S D).trans le_sup_left)
    · exact inf_le_right.trans ((low_le_lows U (mem_erase.mpr ⟨hji,hj⟩)).trans le_sup_right)
  obtain ⟨p,hp,g,hg,rfl⟩ := Submodule.mem_sup.mp (cut hh)
  have hr : g ∈ vanish F (G.K S) := by
    have hv := (split_subset _ _ _ _ hp).1
    simpa using (vanish F (G.K S)).sub_mem hf.1 hv
  refine Submodule.add_mem _ hp ?_
  have hs : ∑ v : X, gate i (slice F v) g = g := by
    ext x
    simp [Finset.sum_apply,gate_apply,slice]
  rw [← hs]
  apply Submodule.sum_mem
  intro v _
  obtain ⟨W,T,hv,hW⟩ := pieces v
  have hd' := erase_subset_erase i hd
  have h := transfer hv hd' hW (show g ∈ _ ⊓ _ from ⟨hr,hg⟩)
  have hm : splitSpace U G S (D.erase i) ≤ splitSpace U G S D :=
    iSup₂_le fun j hj => le_iSup₂_of_le j (mem_of_mem_erase hj) le_rfl
  exact hm h

end Ramsey.Implant
