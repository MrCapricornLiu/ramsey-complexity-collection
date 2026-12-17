module
public import Ramsey.Palette.Defs

@[expose] public section
/-! # Inserting a missing colour, by gating or interpolation -/

noncomputable section
open Function
namespace Ramsey.Palette

variable {ι X C F : Type} [DecidableEq ι] [DecidableEq C] [Field F]
variable {σ : X → C} {U : Submodule F (X → F)}
variable {S J : Finset ι} {R : Finset C} {c d : C}
variable {i : ι} {f : Arr ι X F}

omit [DecidableEq ι] [DecidableEq C] in
theorem shrink_colours {T : Finset C} (h : T ⊆ R) {x : ι → X} (hx : (board σ T).K S x) :
    (board σ R).K S x :=
  ⟨fun j hj => h (hx.1 j hj), hx.2⟩

theorem extend (hc : c ∈ R) {x : ι → X} (hx : (board σ (R.erase c)).K (S.erase i) x)
    (hi : σ (x i) = c) : (board σ R).K S x := by
  have h (j) (hj : j ∈ S) (hn : j ≠ i) :=
    Finset.mem_erase.mp (hx.1 j (Finset.mem_erase.mpr ⟨hn, hj⟩))
  constructor
  · intro j hj
    by_cases hn : j = i
    · rwa [hn, hi]
    · exact (h j hj hn).2
  · intro j hj k hk he
    change σ (x j) = σ (x k) at he
    by_cases hj' : j = i
    · by_cases hk' : k = i
      · exact hj'.trans hk'.symm
      · exact False.elim ((h k hk hk').1 (he.symm.trans (hj' ▸ hi)))
    by_cases hk' : k = i
    · exact False.elim ((h j hj hj').1 (he.trans (hk' ▸ hi)))
    exact hx.2 (Finset.mem_erase.mpr ⟨hj', hj⟩) (Finset.mem_erase.mpr ⟨hk', hk⟩) he

def mask (σ : X → C) (c : C) (x : X) : F := if σ x = c then 1 else 0

theorem extend_gate (hc : c ∈ R) (hi : i ∉ J) (hf : f ∈ mix U (board σ R) S J) :
    gate i (mask σ c) f ∈ mix U (board σ (R.erase c)) (S.erase i) J := by
  obtain ⟨g,hg,p,hp,rfl⟩ := Submodule.mem_sup.mp hf
  rw [map_add]
  refine Submodule.mem_sup.mpr ⟨_, ?_, _, gate_lows _ hi hp, rfl⟩
  intro x hx
  by_cases e : σ (x i) = c
  · rw [gate_apply, hg _ (extend hc hx e), mul_zero]
  · simp [gate_apply, mask, e]

theorem extend_freeze [Fintype X] (hc : c ∈ R) (hi : i ∉ J)
    (hf : f ∈ mix U (board σ R) S J) {v : X} (hv : σ v = c) :
    freeze i v f ∈ mix U (board σ (R.erase c)) (S.erase i) J := by
  obtain ⟨g,hg,p,hp,rfl⟩ := Submodule.mem_sup.mp hf
  rw [map_add]
  refine Submodule.mem_sup.mpr ⟨_, ?_, _, freeze_lows _ hi hp, rfl⟩
  intro x hx
  rw [freeze_apply]
  exact hg _ (extend hc ((board σ (R.erase c)).free (Finset.notMem_erase i S) x hx v)
    (by rwa [update_self]))

omit [DecidableEq ι] in
theorem Rich.interpolate [Fintype X] (h : Rich σ U) (c : C) :
    ∃ A : Finset X, (∀ v ∈ A, σ v = c) ∧ ∃ a : X → X → F,
      ∀ f ∈ U, ∀ x, f x = ∑ y ∈ A, a x y * f y := by
  classical
  let T := Finset.univ.filter (fun x => σ x = c)
  have he : ∀ f ∈ U, (∀ x ∈ T, f x = 0) → f = 0 :=
    fun f hf hT => h c f hf fun x hx => hT x (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx⟩)
  obtain ⟨A, hA, -, ha⟩ := interpolation he
  exact ⟨A, fun _ hx => (Finset.mem_filter.mp (hA hx)).2, ha⟩

theorem extend_low [Fintype X] (h : Rich σ U) (hc : c ∈ R) (hi : i ∉ J)
    (hl : f ∈ low U i) (hf : f ∈ mix U (board σ R) S J) :
    f ∈ mix U (board σ (R.erase c)) (S.erase i) J := by
  obtain ⟨A, hA, a, ha⟩ := h.interpolate c
  have he : f = ∑ v ∈ A, gate i (fun z => a z v) (freeze i v f) := by
    funext x
    rw [Finset.sum_apply]
    simpa only [update_eq_self, gate_apply, freeze_apply] using ha _ (hl x) (x i)
  rw [he]
  exact Submodule.sum_mem _ fun v hv => gate_mix _ hi (extend_freeze hc hi hf (hA _ hv))

end Ramsey.Palette
