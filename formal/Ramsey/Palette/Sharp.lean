module
public import Ramsey.Palette.Rectangle

@[expose] public section
/-! # Sharpness of the deletion threshold -/

noncomputable section
open Function
namespace Ramsey.Palette

variable {ι X C F : Type} [DecidableEq ι] [DecidableEq C] [Field F]
variable {σ : X → C} {U : Submodule F (X → F)}
variable {S J : Finset ι} {R : Finset C} {c d : C}
variable {i : ι} {f : Arr ι X F}

variable {T : Finset ι} {B : Finset C}

omit [DecidableEq ι] in
private theorem legal {a b : ι → C} (ha : ∀ j ∈ T, a j ∈ R \ B) (ha' : Set.InjOn a ↑T)
    (hb : ∀ j ∈ J, b j ∈ B) (hb' : Set.InjOn b ↑J) (hbr : B ⊆ R)
    {x : ι → X} (hx : ∀ j ∈ T, σ (x j) = a j ∨ (j ∈ J ∧ σ (x j) = b j)) :
    (board σ R).K T x := by
  constructor
  · intro j hj
    rcases hx j hj with he | ⟨h,he⟩
    · rw [he]; exact (Finset.mem_sdiff.mp (ha j hj)).1
    · rw [he]; exact hbr (hb j h)
  intro j hj k hk he
  change σ (x j) = σ (x k) at he
  rcases hx j hj with h₁ | ⟨hj',h₁⟩ <;> rcases hx k hk with h₂ | ⟨hk',h₂⟩ <;>
    rw [h₁,h₂] at he
  · exact ha' hj hk he
  · exact False.elim ((Finset.mem_sdiff.mp (ha j hj)).2 (he.symm ▸ hb k hk'))
  · exact False.elim ((Finset.mem_sdiff.mp (ha k hk)).2 (he ▸ hb j hj'))
  · exact hb' hj' hk' he

variable [Fintype X] [Nonempty X]

theorem Rich.not_mix (h : Rich σ U) (hu : (1 : X → F) ∈ U) (hj : J ⊆ T)
    (hb : B.card = J.card) (hbr : B ⊆ R) (hc : (R \ B).card = T.card) :
    avoid σ T B ∉ mix U (board σ R) T J := by
  classical
  let _ : Nonempty C := ⟨σ (Classical.arbitrary X)⟩
  obtain ⟨a,ha,ha'⟩ := assign T _ hc.symm
  obtain ⟨b,hb₁,hb₂⟩ := assign J _ hb.symm
  let P := fun x : ι → X => ∀ j ∈ T, σ (x j) = a j ∨ (j ∈ J ∧ σ (x j) = b j)
  have he : ∀ x, P x → (board σ R).K T x := fun _ => legal ha ha' hb₁ hb₂ hbr
  obtain ⟨y,hy⟩ := Classical.axiomOfChoice (fun j : ι => h.surjective hu (a j))
  have hy' : P y := fun j _ => Or.inl (hy j)
  have h1 : avoid (F := F) σ T B y = 1 :=
    avoid_one fun j ht => by rw [hy]; exact (Finset.mem_sdiff.mp (ha j ht)).2
  intro hf
  obtain ⟨p,hp,q,hq,heq⟩ := Submodule.mem_sup.mp hf
  have hh : ∀ x, P x → avoid σ T B x = q x := by
    intro x hx
    rw [← heq, Pi.add_apply, hp x (he x hx), zero_add]
  apply one_ne_zero (h1.symm.trans (h.strip P ?_ hq hh y hy'))
  intro j ht
  refine ⟨b j, fun x hx v hv => ?_⟩
  have hv' : σ (update x j v j) = b j := by rwa [update_self]
  have hp' : P (update x j v) := by
    intro k hk
    by_cases e : k = j
    · subst k; exact Or.inr ⟨ht,hv'⟩
    · rw [update_of_ne e]; exact hx k hk
  exact ⟨hp', avoid_zero (he _ hp').2 (hj ht) (by rw [hv']; exact hb₁ j ht)⟩

/-- For any legal triple of indices, the threshold s+j cannot be decreased
by one. No monotonicity for still smaller boards is asserted. -/
theorem Rich.sharp (h : Rich σ U) (hu : (1 : X → F) ∈ U) (hi : i ∈ S)
    (hj : J ⊆ S.erase i) (hr : R.card + 1 = S.card + J.card) :
    ¬Detects U (board σ R) S i J := by
  have hs := Finset.card_pos.mpr (show S.Nonempty from ⟨i,hi⟩)
  obtain ⟨B,hbr,hb⟩ := Finset.exists_subset_card_eq (show J.card ≤ R.card by omega)
  have hc : (R \ B).card = (S.erase i).card := by
    rw [Finset.card_sdiff_of_subset hbr, Finset.card_erase_of_mem hi]
    omega
  intro hd
  exact h.not_mix hu hj hb hbr hc (hd ⟨avoid_low hu (Finset.notMem_erase _ _),
    avoid_mix hu hi hj hb hc⟩)

end Ramsey.Palette
