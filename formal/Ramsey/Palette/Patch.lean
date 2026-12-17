module
public import Ramsey.Palette.Fibre

@[expose] public section
/-! # Patching after the deletion of a colour -/

noncomputable section
open Function
namespace Ramsey.Palette

variable {ι X C F : Type} [DecidableEq ι] [DecidableEq C] [Field F]
variable {σ : X → C} {U : Submodule F (X → F)}
variable {S J : Finset ι} {R : Finset C} {c d : C}
variable {i : ι} {f : Arr ι X F}

/-- Split off the low part in coordinate i. With two colours deleted we can
test this part independently. Gating then makes the i-th entry free. -/
theorem patch_one (hc : c ∈ R)
    (hf : f ∈ mix U (board σ R) S J)
    (hz : f ∈ vanish F ((board σ (R.erase c)).K S))
    (hd : i ∈ J → Detects U (board σ (R.erase c)) S i (J.erase i)) :
    gate i (mask σ c) f ∈ mix U (board σ (R.erase c)) (S.erase i) (J.erase i) := by
  by_cases hij : i ∈ J
  · obtain ⟨p,hp,-,hrem⟩ := mix_decompose hf i
    let N := mix U (board σ (R.erase c)) S (J.erase i)
    have h₁ : f ∈ N := (show vanish F _ ≤ N from le_sup_left) hz
    have h₂ : f - p ∈ N :=
      mix_le U (fun _ => shrink_colours (Finset.erase_subset c R)) (Finset.Subset.refl _) hrem
    have hp' : p ∈ mix U (board σ (R.erase c)) (S.erase i) (J.erase i) := by
      apply hd hij
      exact ⟨hp, by simpa [N, mix] using N.sub_mem h₁ h₂⟩
    have h := Submodule.add_mem _ (extend_gate hc (Finset.notMem_erase i J) hrem)
      (gate_mix (mask σ c) (Finset.notMem_erase i J) hp')
    rwa [← map_add, sub_add_cancel] at h
  · rw [Finset.erase_eq_of_notMem hij]
    exact extend_gate hc hij hf

/-- On legal tuples using the distinguished colour there is a unique
position at which its gate is open. -/
theorem reassemble (hz : f ∈ vanish F ((board σ (R.erase c)).K S))
    (hh : ∀ i ∈ S, gate i (mask σ c) f ∈ mix U (board σ (R.erase c)) (S.erase i) (J.erase i)) :
    f ∈ mix U (board σ R) S J := by
  let M := mix U (board σ R) S J
  let g := fun i : ι => gate i (mask σ c) f
  have hm : ∀ i ∈ S, g i ∈ M := by
    intro i hi
    obtain ⟨b,hb,p,hp,he⟩ := Submodule.mem_sup.mp (hh i hi)
    refine Submodule.mem_sup.mpr ⟨gate i (mask σ c) b, ?_, gate i (mask σ c) p,
      (show lows U (J.erase i) ≤ lows U J from iSup₂_le fun j hj =>
        low_le_lows U (Finset.mem_of_mem_erase hj))
        (gate_lows _ (Finset.notMem_erase i J) hp), ?_⟩
    · intro x hx
      by_cases e : σ (x i) = c
      · have hx' : (board σ (R.erase c)).K (S.erase i) x := by
          refine ⟨fun j hj => Finset.mem_erase.mpr ⟨?_, hx.1 j (Finset.mem_of_mem_erase hj)⟩,
            hx.2.mono (Finset.erase_subset i S)⟩
          intro hj'
          exact (Finset.mem_erase.mp hj).1
            (hx.2 (Finset.mem_of_mem_erase hj) hi (hj'.trans e.symm))
        rw [gate_apply, hb x hx', mul_zero]
      · simp [gate_apply, mask, e]
    · rw [← map_add, he]
      funext x
      by_cases e : σ (x i) = c <;> simp [g, gate_apply, mask, e]
  have hr : f - ∑ i ∈ S, g i ∈ vanish F ((board σ R).K S) := by
    intro x hx
    rw [Pi.sub_apply, Finset.sum_apply, sub_eq_zero]
    by_cases ht : ∃ i ∈ S, σ (x i) = c
    · obtain ⟨i,hi,he⟩ := ht
      rw [Finset.sum_eq_single_of_mem i hi]
      · simp [g, gate_apply, mask, he]
      intro j hj hji
      have hn : σ (x j) ≠ c := fun e => hji (hx.2 hj hi (e.trans he.symm))
      simp [g, gate_apply, mask, hn]
    · push Not at ht
      have he : (board σ (R.erase c)).K S x :=
        ⟨fun j hj => Finset.mem_erase.mpr ⟨ht j hj, hx.1 j hj⟩, hx.2⟩
      rw [hz x he, Finset.sum_eq_zero (fun j hj => by simp [g, gate_apply, mask, ht j hj])]
  have hr' : f - ∑ i ∈ S, g i ∈ M := (show vanish F _ ≤ M from le_sup_left) hr
  simpa using M.add_mem hr' (M.sum_mem hm)

end Ramsey.Palette
