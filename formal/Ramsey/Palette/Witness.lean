module
public import Ramsey.Palette.Avoid

@[expose] public section
/-! # Full-board equality via the single spare position -/

noncomputable section
open Function
namespace Ramsey.Palette

variable {ι X C F : Type} [DecidableEq ι] [DecidableEq C] [Field F]
variable {σ : X → C} {U : Submodule F (X → F)}
variable {S J : Finset ι} {R : Finset C} {c d : C}
variable {i : ι} {f : Arr ι X F}

variable {B : Finset C}

theorem replace_special (hi : i ∈ S) (hcard : (R \ B).card = (S.erase i).card) :
    avoid σ (S.erase i) B - proxy σ i (S.erase i) B ∈ vanish F ((board σ R).K S) := by
  intro x hx
  have hinj : Set.InjOn (σ ∘ x) ↑(S.erase i) := hx.2.mono (Finset.erase_subset i S)
  rw [Pi.sub_apply, sub_eq_zero, proxy, Finset.sum_apply]
  by_cases hc : σ (x i) ∈ B
  · rw [Finset.sum_eq_single_of_mem (σ (x i)) hc]
    · rw [gate_apply, mask, ite_eq_left rfl, one_mul]
      by_cases he : ∀ j ∈ S.erase i, σ (x j) ∉ B
      · rw [avoid_one he, avoid_one (fun j hj h => he j hj (Finset.mem_of_mem_erase h))]
      push Not at he
      obtain ⟨j,hj,hb⟩ := he
      have hn : σ (x j) ≠ σ (x i) := fun e =>
        (Finset.mem_erase.mp hj).1 (hx.2 (Finset.mem_of_mem_erase hj) hi e)
      rw [avoid_zero hinj hj hb, avoid_zero hinj hj (Finset.mem_erase.mpr ⟨hn,hb⟩)]
    intro v _ hv
    simp [gate_apply, mask, Ne.symm hv]
  · rw [Finset.sum_eq_zero (fun v hv => by
        have hn : σ (x i) ≠ v := fun e => hc (e.symm ▸ hv)
        simp [gate_apply, mask, hn])]
    have hhit : ∃ j ∈ S.erase i, σ (x j) ∈ B := by
      by_contra! h
      have hsub : S.image (σ ∘ x) ⊆ R \ B := by
        intro y hy
        obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hy
        refine Finset.mem_sdiff.mpr ⟨hx.1 j hj, ?_⟩
        by_cases e : j = i
        · subst j; exact hc
        exact h j (Finset.mem_erase.mpr ⟨e,hj⟩)
      have hle := Finset.card_le_card hsub
      rw [Finset.card_image_of_injOn hx.2, hcard] at hle
      exact (Finset.card_erase_lt_of_mem hi).not_ge hle
    obtain ⟨j,hj,hb⟩ := hhit
    exact avoid_zero hinj hj hb

theorem avoid_mix (hu : (1 : X → F) ∈ U) (hi : i ∈ S) (hj : J ⊆ S.erase i)
    (hb : B.card = J.card) (hcard : (R \ B).card = (S.erase i).card) :
    avoid σ (S.erase i) B ∈ mix U (board σ R) S J := by
  exact Submodule.mem_sup.mpr ⟨_, replace_special hi hcard, _,
    proxy_lows hu (fun hi' => Finset.notMem_erase _ _ (hj hi')) hb, sub_add_cancel _ _⟩

end Ramsey.Palette
