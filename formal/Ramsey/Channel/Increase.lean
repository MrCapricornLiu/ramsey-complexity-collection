module
public import Ramsey.Channel.Code

/-! # The one-coordinate dimension jump and the EXIT area derivative -/

@[expose] public section
noncomputable section
open scoped Classical BigOperators
open Finset Function Module Submodule
namespace Ramsey.Channel
open Threshold

variable {I : Type} [Fintype I] [DecidableEq I]

theorem drop (C : Code I) (x : I → Bool) (i : I) :
    count C x = count C (update x i false) + if active (short C x) i then 1 else 0 := by
  let U := short C x
  let V := short C (update x i false)
  have hle : V ≤ U := fun z hz => ((short_drop _ _ _ _).mp hz).1
  split
  · rename_i h
    obtain ⟨z,hz,hz'⟩ := h
    have hlt : V < U := lt_of_le_not_ge hle fun h => hz' (((short_drop _ _ _ _).mp (h hz)).2)
    have hr : U ≤ V ⊔ span K ({z} : Set (I → K)) := by
      intro f hf
      by_cases he : f i = 0
      · exact (le_sup_left : V ≤ V ⊔ span K ({z} : Set (I → K)))
          ((short_drop _ _ _ _).mpr ⟨hf,he⟩)
      have he' : f i = z i :=
        (show ∀ a b : K, a ≠ 0 → b ≠ 0 → a = b by decide) _ _ he hz'
      have hm : f - z ∈ V := (short_drop _ _ _ _).mpr
        ⟨U.sub_mem hf hz,by simp [he']⟩
      exact Submodule.mem_sup.mpr ⟨_,hm,z,subset_span (Set.mem_singleton _),sub_add_cancel f z⟩
    have h := Submodule.finrank_sup_add_finrank_inf_eq V (span K ({z} : Set (I → K)))
    have h₁ : finrank K (span K ({z} : Set (I → K))) ≤ 1 := by
      simpa using finrank_span_le_card (R:=K) ({z} : Set (I → K))
    have h₂ := Submodule.finrank_mono hr
    have h₃ := Submodule.finrank_lt_finrank_of_lt hlt
    change finrank K U = finrank K V + 1
    omega
  rename_i hn
  have h : U = V := le_antisymm (fun z hz => (short_drop _ _ _ _).mpr
    ⟨hz,not_ne_iff.mp fun he => hn ⟨z,hz,he⟩⟩) hle
  exact (congrArg (fun W : Code I => finrank K W) h).trans (Nat.add_zero _).symm

def amount (C : Code I) (x : I → Bool) : ℝ := count C x

omit [DecidableEq I] in
theorem amount_mono (C : Code I) : Monotone (amount C) :=
  fun _ _ h => Nat.cast_le.mpr (count_mono C h)

theorem amount_diff (C : Code I) (x : I → Bool) (i : I) :
    diff i (amount C) x = bit (extrinsic C i x) := by
  unfold diff amount
  rw [drop C (update x i true) i,update_idem]
  by_cases h : active (short C (update x i true)) i <;> simp [bit,extrinsic,h]

theorem short_support (C : Code I) (x : I → Bool) :
    ((supp (short C x)).card : ℝ) = ∑ i, (amount C x - amount C (update x i false)) := by
  rw [supp,← sum_boole]
  refine sum_congr rfl fun i _ => ?_
  unfold amount
  rw [drop C x i]
  split <;> simp

theorem area_deriv (C : Code I) (p : ℝ) :
    HasDerivAt (fun q => avg q (amount C)) (∑ i, prob p (extrinsic C i)) p := by
  have he : slope (amount C) p = ∑ i, prob p (extrinsic C i) := by
    unfold slope prob
    refine sum_congr rfl fun i _ => congrArg _ (funext fun x => amount_diff C x i)
  rw [← he]
  exact russo _ _

theorem mean_support (C : Code I) (p : ℝ) :
    avg p (fun x => ((supp (short C x)).card : ℝ)) = p * ∑ i, prob p (extrinsic C i) := by
  simp only [short_support]
  rw [inside_eq]
  exact congrArg (p * ·) ((russo _ p).unique (area_deriv C p))

omit [DecidableEq I] in
theorem mean_ends (C : Code I) :
    avg 0 (amount C) = 0 ∧ avg 1 (amount C) = (finrank K C : ℝ) := by
  constructor
  · rw [show (0:ℝ) = bit false from rfl,avg_end]
    rw [amount,count,short_false]
    simp [bit]
  rw [show (1:ℝ) = bit true from rfl,avg_end]
  rw [amount,count,short_true]

end Ramsey.Channel
