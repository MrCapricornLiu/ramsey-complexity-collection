module
public import Ramsey.Guards.Joint

/-! # Second moment on ordered grids with prescribed labels -/

@[expose] public section
noncomputable section
open Finset Filter Function Module Submodule
open scoped Classical BigOperators
namespace Ramsey.Guards

section
abbrev Grid (h R : ℕ) := Fin h × Fin R
abbrev Choice (h R : ℕ) := Fin h → Fin R

variable {h q R : ℕ}

def pick (a : Choice h R) : Fin h ↪ Grid h R :=
  ⟨fun i => (i,a i), fun _ _ he => congrArg Prod.fst he⟩

def Hit (f : Addr h → Addr q) (a : Choice h R) (x : Grid h R → Cell h q) : Prop :=
  Fits f univ (x ∘ pick a)

def shared (a b : Choice h R) : Finset (Fin h) := univ.filter fun i => a i = b i

theorem hit_avg (hh : 0 < h) (f : Addr h → Addr q) (a : Choice h R) :
    (𝔼 x, mark (Hit f a x)) = mass h q h := by
  simpa [Hit] using single_mass hh f (pick a)

theorem paired_avg (hh : 0 < h) (f : Addr h → Addr q) (a b : Choice h R) :
    (𝔼 x, mark (Hit f a x) * mark (Hit f b x)) * mass h q (shared a b).card =
      (mass h q h)^2 := by
  have hs (x : Grid h R → Cell h q) (hx : Hit f a x) :
      Fits f (shared a b) (x ∘ pick b) := by
    apply Fits.restrict hx (subset_univ _)
    intro i hi
    have he := (mem_filter.mp hi).2
    change x (i,b i) = x (i,a i)
    rw [he]
  have hp (i : Fin h) (hi : i ∉ shared a b) (x : Grid h R → Cell h q) (p : Cell h q) :
      Hit f a (update x (pick b i) p) ↔ Hit f a x := by
    have he : (update x (pick b i) p) ∘ pick a = x ∘ pick a := by
      funext j
      have hn : pick a j ≠ pick b i := by
        intro eq
        have hij : j = i := congrArg Prod.fst eq
        subst j
        exact hi (mem_filter.mpr ⟨mem_univ _,congrArg Prod.snd eq⟩)
      simp only [comp_apply, update_of_ne hn]
    unfold Hit
    rw [he]
  have hm := joint_mass hh f (pick b) (Hit f a) (shared a b) hs hp
  rw [hit_avg hh, Fintype.card_fin] at hm
  simp only [mark_and] at hm
  exact hm.trans (pow_two _).symm

theorem paired_bound (hh : 0 < h) (f : Addr h → Addr q) (a b : Choice h R) :
    (𝔼 x, mark (Hit f a x) * mark (Hit f b x)) ≤
      (mass h q h)^2 * ∏ i, if a i = b i then overlapWeight h q else 1 := by
  have hc : (shared a b).card ≤ h := by
    simpa using card_le_univ (shared a b)
  have hp : 0 ≤ (𝔼 x, mark (Hit f a x) * mark (Hit f b x)) :=
    expect_nonneg fun _ _ => mul_nonneg (mark_nonneg _) (mark_nonneg _)
  have he : (∏ i, if a i = b i then overlapWeight h q else 1) =
      overlapWeight h q ^ (shared a b).card := by
    rw [← prod_filter, prod_const]
    rfl
  rw [he, ← paired_avg hh f a b, mul_assoc]
  exact le_mul_of_one_le_right hp (mass_weight hc)

end

section
variable {h q R : ℕ}

theorem small_power {x : ℝ} (hh : 0 < h) (hx : 0 ≤ x) (hl : 2*h*x ≤ 1) :
    (1+x)^h ≤ 2 := by
  have h₁ : (1 : ℝ) ≤ h := by exact_mod_cast hh
  have hx' : x ≤ 1 := by nlinarith
  have hb : 1/2 ≤ (1-x)^h := by
    have hb := one_add_mul_le_pow (show -2 ≤ -x by linarith) h
    rw [← sub_eq_add_neg] at hb
    linarith
  have hs : ((1-x)*(1+x))^h ≤ 1 := by
    exact pow_le_one₀ (mul_nonneg (by linarith) (by linarith)) (by nlinarith)
  rw [mul_pow] at hs
  nlinarith [mul_le_mul_of_nonneg_right hb (show 0 ≤ (1+x)^h by positivity)]

theorem coordinate_avg (a : Fin R) (w : ℝ) :
    (𝔼 b : Fin R, if a = b then w else 1) = 1 + (w-1)/R := by
  have : Nonempty (Fin R) := ⟨a⟩
  have he (b : Fin R) : (if a = b then w else 1) =
      1 + (if a = b then w-1 else 0) := by
    split <;> ring
  simp_rw [he]
  rw [expect_add_distrib, Fintype.expect_const, Fintype.expect_eq_sum_div_card,
    Fintype.card_fin, Fintype.sum_ite_eq]

theorem overlap_bound (hh : 0 < h) (hr : 0 < R) (a : Choice h R)
    (hl : 2*h*overlapWeight h q ≤ R) :
    (𝔼 b : Choice h R, ∏ i, if a i = b i then overlapWeight h q else 1) ≤ 2 := by
  rw [avg_product (fun i b => if a i = b then overlapWeight h q else 1)]
  simp_rw [coordinate_avg]
  rw [prod_const, card_univ, Fintype.card_fin]
  have hw : (1:ℝ) ≤ overlapWeight h q := one_le_pow₀ (by norm_num)
  apply small_power hh (div_nonneg (by linarith) (by positivity))
  rw [← mul_div_assoc, div_le_iff₀ (by positivity)]
  linarith [show 0 ≤ (h:ℝ) by positivity]

end

section
variable {h q R : ℕ}

def score (f : Addr h → Addr q) (x : Grid h R → Cell h q) : ℝ :=
  𝔼 a, mark (Hit f a x)

theorem score_avg (hh : 0 < h) (hr : 0 < R) (f : Addr h → Addr q) :
    (𝔼 x : Grid h R → Cell h q, score f x) = mass h q h := by
  have : NeZero R := ⟨hr.ne'⟩
  unfold score
  rw [expect_comm]
  simp_rw [hit_avg hh]
  exact Fintype.expect_const _

theorem score_sq (hh : 0 < h) (hr : 0 < R) (f : Addr h → Addr q)
    (hl : 2*h*overlapWeight h q ≤ R) :
    (𝔼 x : Grid h R → Cell h q, (score f x)^2) ≤ 2*(mass h q h)^2 := by
  have : NeZero R := ⟨hr.ne'⟩
  have hs (x : Grid h R → Cell h q) :
      (score f x)^2 = 𝔼 a, 𝔼 b, mark (Hit f a x) * mark (Hit f b x) := by
    rw [pow_two]
    unfold score
    rw [expect_mul]
    exact expect_congr rfl fun a _ => mul_expect _ _ _
  simp_rw [hs]
  rw [expect_comm]
  refine expect_le univ_nonempty fun a _ => ?_
  rw [expect_comm]
  calc
    _ ≤ 𝔼 b : Choice h R, (mass h q h)^2 *
          ∏ i, if a i = b i then overlapWeight h q else 1 :=
      expect_le_expect fun b _ => paired_bound hh f a b
    _ ≤ _ := by
      rw [← mul_expect, mul_comm 2]
      exact mul_le_mul_of_nonneg_left (overlap_bound hh hr a hl) (sq_nonneg _)

/-- A whole grid fails with probability at most one half. -/
theorem grid_miss (hh : 0 < h) (hr : 0 < R) (f : Addr h → Addr q)
    (hl : 2*h*overlapWeight h q ≤ R) :
    (𝔼 x : Grid h R → Cell h q, mark (¬∃ a, Hit f a x)) ≤ 1/2 := by
  have := cells_nonempty h q hh
  let p := mass h q h
  have hp : 0 < p := mass_pos le_rfl
  have hm (x : Grid h R → Cell h q) :
      mark (¬∃ a, Hit f a x) * (4*p^2) ≤ (score f x)^2 - 4*p*score f x + 4*p^2 := by
    by_cases hs : ∃ a, Hit f a x
    · rw [mark_not (not_not.mpr hs), zero_mul]
      nlinarith [sq_nonneg (score f x - 2*p)]
    · rw [mark_of hs, one_mul]
      push Not at hs
      have hz : score f x = 0 := by simp [score,hs]
      rw [hz]
      linarith
  apply le_of_mul_le_mul_right _ (show 0 < 4*p^2 by positivity)
  rw [expect_mul]
  refine (expect_le_expect fun x _ => hm x).trans ?_
  rw [expect_add_distrib, expect_sub_distrib, ← mul_expect,
    Fintype.expect_const, score_avg hh hr f]
  unfold p
  linarith [score_sq hh hr f hl]

end


end Ramsey.Guards
