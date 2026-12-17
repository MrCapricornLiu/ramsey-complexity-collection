module
public import Ramsey.Palette.Detection

@[expose] public section
/-! # A witness supported on tuples avoiding a set of colours -/

noncomputable section
open Function
namespace Ramsey.Palette

variable {ι X C F : Type} [DecidableEq ι] [DecidableEq C] [Field F]
variable {σ : X → C} {U : Submodule F (X → F)}
variable {S J : Finset ι} {R : Finset C} {c d : C}
variable {i : ι} {f : Arr ι X F}

variable {T K : Finset ι} {B : Finset C}

/-- Extension off the board is arbitrary. On a legal tuple, each factor is
the indicator for the absence of the corresponding colour. -/
def avoid (σ : X → C) (T : Finset ι) (B : Finset C) : Arr ι X F :=
  fun x => ∏ v ∈ B, (1 - ∑ j ∈ T, mask σ v (x j))

omit [DecidableEq ι] in
theorem avoid_one {x : ι → X} (h : ∀ j ∈ T, σ (x j) ∉ B) :
    avoid (F := F) σ T B x = 1 := by
  apply Finset.prod_eq_one
  intro v hv
  rw [Finset.sum_eq_zero]
  · exact sub_zero _
  intro j hj
  have e : σ (x j) ≠ v := fun e => h j hj (e.symm ▸ hv)
  simp [mask, e]

omit [DecidableEq ι] in
theorem avoid_zero {x : ι → X} (h : Set.InjOn (σ ∘ x) ↑T)
    {j : ι} (hj : j ∈ T) (hb : σ (x j) ∈ B) : avoid (F := F) σ T B x = 0 := by
  apply Finset.prod_eq_zero hb
  rw [Finset.sum_eq_single_of_mem j hj]
  · simp [mask]
  intro u hu hne
  have e : σ (x u) ≠ σ (x j) := fun e => hne (h hu hj e)
  simp [mask, e]

theorem avoid_low (hu : (1 : X → F) ∈ U) (hi : i ∉ T) :
    avoid σ T B ∈ low U i := by
  intro x
  have he : (fun v => avoid (F := F) σ T B (update x i v)) =
      avoid (F := F) σ T B x • (1 : X → F) := by
    funext v
    simp only [Pi.smul_apply, Pi.one_apply, smul_eq_mul, mul_one, avoid]
    apply Finset.prod_congr rfl
    intro _ _
    congr 1
    apply Finset.sum_congr rfl
    intro j hj
    rw [update_of_ne (show j ≠ i by rintro rfl; contradiction)]
  rw [he]
  exact U.smul_mem _ hu

theorem lows_sub (hk : K ⊆ J) (hf : f ∈ lows U K) : f ∈ lows U J :=
  (show lows U K ≤ lows U J from iSup₂_le fun _ hi => low_le_lows U (hk hi)) hf

/-- A product of fewer than |J| factors, each a sum of one-position tests,
misses at least one position from J in each expanded term. -/
theorem avoid_lows (hu : (1 : X → F) ∈ U) (h : B.card < J.card) :
    avoid σ T B ∈ lows U J := by
  induction B using Finset.induction_on generalizing J with
  | empty =>
    obtain ⟨j,hj⟩ := Finset.card_pos.mp (show 0 < J.card by omega)
    apply low_le_lows _ hj
    intro x
    simp only [avoid, Finset.prod_empty]
    exact hu
  | @insert v B hn ih =>
    rw [Finset.card_insert_of_notMem hn] at h
    have he : avoid (F := F) σ T (insert v B) = avoid σ T B -
        ∑ j ∈ T, gate j (mask σ v) (avoid σ T B) := by
      funext x
      simp only [avoid, Finset.prod_insert hn, sub_mul, one_mul,
        Pi.sub_apply, Finset.sum_mul, Finset.sum_apply, gate_apply]
    rw [he]
    apply Submodule.sub_mem _ (ih (by omega))
    apply Submodule.sum_mem
    intro j _
    have hj : B.card < (J.erase j).card := by
      by_cases he : j ∈ J
      · rw [Finset.card_erase_of_mem he]; omega
      · rw [Finset.erase_eq_of_notMem he]; omega
    exact lows_sub (Finset.erase_subset j J) (gate_lows _ (Finset.notMem_erase j J) (ih hj))

def proxy (σ : X → C) (i : ι) (T : Finset ι) (B : Finset C) : Arr ι X F :=
  ∑ c ∈ B, gate i (mask σ c) (avoid σ T (B.erase c))

theorem proxy_lows (hu : (1 : X → F) ∈ U) (hi : i ∉ J) (hb : B.card = J.card) :
    proxy σ i T B ∈ lows U J := by
  apply Submodule.sum_mem
  intro c hc
  have := Finset.card_pos.mpr (show B.Nonempty from ⟨c,hc⟩)
  exact gate_lows _ hi (avoid_lows hu (by rw [Finset.card_erase_of_mem hc]; omega))

end Ramsey.Palette
