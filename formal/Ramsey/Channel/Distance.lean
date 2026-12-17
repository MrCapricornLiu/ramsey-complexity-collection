module
public import Ramsey.Channel.Median
public import Ramsey.Threshold.Boundary

/-! # The boundary of the block event knows the minimum distance -/

@[expose] public section
noncomputable section
open scoped Classical BigOperators
open Finset Function Module Submodule
namespace Ramsey.Channel
open Threshold

open Real
variable {I : Type} [Fintype I]

def Distance (C : Code I) (D : ℝ) : Prop :=
  ∀ z ∈ C, z ≠ 0 → D ≤ ((univ.filter fun i => z i ≠ 0).card : ℝ)

theorem block_sub {C U : Code I} (hu : U ≤ C) {p : ℝ} (hp : p ∈ Set.Icc (0:ℝ) 1) :
    prob p (block U) ≤ prob p (block C) := by
  apply ordered hp
  intro x
  by_cases he : block U x = true
  · obtain ⟨z,hz,hn,hx⟩ := (block_iff U x).mp he
    simp [bit,he,(block_iff C x).mpr ⟨z,hu hz,hn,hx⟩]
  simp [bit,he]
  split <;> norm_num

variable [DecidableEq I]

theorem block_drop (C : Code I) (x : I → Bool) (i : I) :
    bit (block C x) - bit (block C (update x i false)) =
      if count C x = 1 ∧ active (short C x) i then 1 else 0 := by
  simp only [bit,block_iff_pos]
  have hd := drop C x i
  rw [hd]
  by_cases h : active (short C x) i
  · cases he : count C (update x i false) <;> simp [h]
  simp [h]

theorem Distance.boundary {C : Code I} {D : ℝ} (h : Distance C D) (x : I → Bool)
    (hx : 0 < inside (block C) x) : D ≤ inside (block C) x := by
  have he : count C x = 1 := by
    by_contra hn
    simp [inside,block_drop,hn] at hx
  have hx' := (block_iff_pos C x).mpr (by omega)
  obtain ⟨z,hz,hn,hx⟩ := (block_iff C x).mp hx'
  have hm : (univ.filter fun i => z i ≠ 0) ⊆ supp (short C x) := by
    intro i hi
    exact mem_supp.mpr ⟨z,⟨hz,hx⟩,(mem_filter.mp hi).2⟩
  have hh : inside (block C) x = ((supp (short C x)).card : ℝ) := by
    simp only [inside,block_drop,he,true_and,supp,sum_boole]
  rw [hh]
  exact (h z hz hn).trans (Nat.cast_le.mpr (card_le_card hm))

theorem block_rate {C : Code I} {D p : ℝ} (h : Distance C D) (hd : 0 ≤ D)
    (hp : 1/2 ≤ p) (hp' : p < 1) (hs : prob p (block C) ≤ 1/2) :
    1/3 * √D * prob p (block C) * √(-log (prob p (block C))) ≤
      slope (fun x => bit (block C x)) p := by
  let f := fun x => bit (block C x)
  have he := BB.boolean_bound hp hp' (show Monotone (block C) from level_mono C 1)
    hd h.boundary hs
  have hid : avg p (inside (block C)) = p * slope f p := inside_eq f p
  rw [hid] at he
  exact he.trans (mul_le_of_le_one_left (slope_nonneg f (bit_mono.comp (level_mono C 1))
    ⟨by linarith,hp'.le⟩) hp'.le)

end Ramsey.Channel
