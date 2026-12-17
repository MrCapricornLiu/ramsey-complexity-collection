module
public import Ramsey.Spectrum.Challenge
public import Ramsey.Evaluate

/-! # A star of missing edges tests exactly one interpolation condition -/

@[expose] public section
noncomputable section
open scoped Classical
open Finset Function
namespace Ramsey.Spectrum

variable {ι X F : Type} [DecidableEq ι] [Field F]
  {i j : ι} {z : X} {A : Set X} {U : Submodule F (X → F)}
  {G : Family ι X} {S J : Finset ι}

/-- Interpolate at a fixed set of labels which work for every partial clique.
The coefficients only see the interpolated position. -/
theorem detect_from [Fintype X] (h : Determines U A) (hj : i ∉ J)
    (ha : ∀ x, G.K (S.erase i) x → ∀ v ∈ A, G.K S (update x i v)) :
    Detects U G S i J := by
  classical
  intro f hf
  obtain ⟨p,hp,q,hq,eq⟩ := Submodule.mem_sup.mp hf.2
  have hd : ∀ u ∈ U, (∀ y ∈ A.toFinite.toFinset, u y = 0) → u = 0 := by
    simpa [Determines] using h
  obtain ⟨T,ht,_,c,hc⟩ := interpolation hd
  have he : f = ∑ v ∈ T, gate i (fun y => c y v) (freeze i v f) := by
    funext x
    rw [Finset.sum_apply]
    simpa only [update_eq_self, gate_apply, freeze_apply] using hc _ (hf.1 x) (x i)
  rw [he]
  apply Submodule.sum_mem
  intro v hv
  apply gate_mix (G:=G) (S:=S.erase i) _ hj
  rw [← eq,map_add]
  apply Submodule.mem_sup.mpr
  exact ⟨_,fun x hx => hp _ (ha x hx v (by simpa using ht hv)),
    _,freeze_lows v hj hq,rfl⟩

theorem regular_of_star [Fintype X] (h : Star G i j z A)
    (ha : Determines U A) (hz : Determines U {x | x ≠ z}) : Regular U G S := by
  intro k hk J hj
  have hn : k ∉ J := fun he => notMem_erase k S (hj he)
  by_cases hki : k = i
  · subst k
    apply detect_from ha hn
    intro x _ v hv
    exact (h _ _).mpr fun _ _ _ => by simpa using hv
  by_cases hkj : k = j
  · subst k
    apply detect_from hz hn
    intro x _ v hv
    exact (h _ _).mpr fun _ _ he => False.elim (hv (by simpa using he))
  intro f hf
  have he : G.K S = G.K (S.erase k) := by
    funext x
    apply propext
    rw [h,h]
    simp [Ne.symm hki,Ne.symm hkj]
  rw [← he]
  exact hf.2

theorem necessary (hij : i ≠ j) (h : Star G i j z A)
    (hr : Regular U G {i,j}) : Determines U A := by
  intro f hf hzero
  let p : Arr ι X F := fun x => if x j = z then f (x i) else 0
  have hl : p ∈ low U i := by
    intro x
    by_cases he : x j = z
    · simpa [p,update_of_ne hij.symm,he] using hf
    simp only [p,update_of_ne hij.symm,ite_eq_right he]
    exact U.zero_mem
  have hv : p ∈ vanish F (G.K {i,j}) := by
    intro x hx
    unfold p
    split
    · exact hzero _ ((h _ _).mp hx (by simp) (by simp) ‹_›)
    rfl
  have ht := hr i (by simp) ∅ (empty_subset _) (show p ∈ _ ⊓ _ from
    ⟨hl,(show vanish F (G.K {i,j}) ≤ _ from le_sup_left) hv⟩)
  have ht' : p ∈ vanish F (G.K (({i,j} : Finset ι).erase i)) := by
    simpa [lows] using ht
  funext v
  have he := ht' (update (fun _ : ι => z) i v) ((h _ _).mpr (fun hi => (notMem_erase _ _ hi).elim))
  simpa [p,update_of_ne hij.symm] using he

theorem star_iff {b l t : ℕ} {B : Set (Vert b)} {w : Vert b}
    {H : Family ι (Vert b)} (hij : i ≠ j) (h : Star H i j w B)
    (hl : l < b) (ht : 2 ≤ t) (F : Type) [Field F] :
    (∀ S : Finset ι, S.card ≤ t → Regular (rm F l) H S) ↔ Determines (rm F l) B := by
  constructor
  · intro hr
    exact necessary hij h (hr _ (le_trans (by simp [hij]) ht))
  intro hd S _
  apply regular_of_star h hd
  intro f hf hz
  apply rm_erasure F l {w} _ f hf
  · exact fun x hx => hz x (by simpa using hx)
  simp only [card_singleton,Fintype.card_fin]
  exact one_lt_pow₀ (by norm_num) (by omega)

end Ramsey.Spectrum
