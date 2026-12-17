module
public import Ramsey.Palette.Defs

@[expose] public section

/-! # Hamming balls determine low-degree functions over any field

An alternating sum over an axis-parallel face vanishes whenever the
dimension of the face exceeds the degree. Applying this to faces through
the centre recovers each value from values closer to the centre.
-/

open Finset
namespace Ramsey.Palette

variable {β F : Type} [Field F] {r : ℕ}

private def flipAt [DecidableEq β] (a : β → Bool) (S : Finset β) (i : β) : Bool :=
  if i ∈ S then !(a i) else a i

private theorem alternating_face [DecidableEq β] (a : β → Bool) (T : Finset β)
    (hT : r < T.card) {f : (β → Bool) → F} (hf : f ∈ rm F r) :
    ∑ S ∈ T.powerset, (-1 : F) ^ S.card * f (flipAt a S) = 0 := by
  refine Submodule.span_induction
    (p := fun u _ => ∑ S ∈ T.powerset, (-1 : F) ^ S.card * u (flipAt a S) = 0)
    ?_ (by simp) ?_ ?_ hf
  · rintro _ ⟨A, hA, rfl⟩
    obtain ⟨i, hi, hi'⟩ := exists_mem_notMem_of_card_lt_card (hA.trans_lt hT)
    rw [← insert_erase hi, sum_powerset_insert (notMem_erase _ _), ← sum_add_distrib]
    refine sum_eq_zero ?_
    intro S hS
    have hiS : i ∉ S := notMem_mono (mem_powerset.mp hS) (notMem_erase _ _)
    have he : bitMon F A (flipAt a (insert i S)) = bitMon F A (flipAt a S) := by
      apply prod_congr rfl
      intro j hj
      have hji : j ≠ i := fun e => hi' (e ▸ hj)
      simp [flipAt, hji]
    simp [he, card_insert_of_notMem hiS, pow_succ]
  · intro u v _ _ hu hv
    simp only [Pi.add_apply, mul_add, sum_add_distrib, hu, hv, add_zero]
  · intro c u _ hu
    simp only [Pi.smul_apply, smul_eq_mul, mul_left_comm _ c, ← mul_sum, hu, mul_zero]

/-- Every closed Hamming ball of radius `r` is a uniqueness set for `rm F r`. -/
theorem rm_ball [Fintype β] {f : (β → Bool) → F} (hf : f ∈ rm F r) (a : β → Bool)
    (h : ∀ x, hammingDist a x ≤ r → f x = 0) : f = 0 := by
  classical
  have hall (T : Finset β) : f (flipAt a T) = 0 := by
    induction T using Finset.strongInductionOn with
    | _ T ih =>
      by_cases hT : T.card ≤ r
      · apply h
        refine le_trans (card_le_card ?_) hT
        intro i hi
        by_contra hi'
        exact (mem_filter.mp hi).2 (by simp [flipAt, hi'])
      have hv := alternating_face a T (lt_of_not_ge hT) hf
      rw [sum_eq_single T] at hv
      · exact (mul_eq_zero.mp hv).resolve_left (by simp)
      · intro S hS hne
        rw [ih S (Finset.ssubset_iff_subset_ne.mpr ⟨mem_powerset.mp hS, hne⟩), mul_zero]
      · simp
  funext x
  let T := univ.filter (fun i => a i ≠ x i)
  have he : flipAt a T = x := by
    funext i
    cases ha : a i <;> cases hx : x i <;> simp [flipAt, T, ha, hx]
  exact he ▸ hall T

end Ramsey.Palette
