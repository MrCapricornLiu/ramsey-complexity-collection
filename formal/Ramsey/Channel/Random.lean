module
public import Ramsey.Channel.Filter
public import Ramsey.Channel.Tail

/-! # Failure probability after separating the low and high weights -/

@[expose] public section
noncomputable section
open scoped Classical BigOperators
open Finset Function Module Submodule
namespace Ramsey.Channel
open Threshold

open Window (light wt)
open Real
variable {I : Type} [Fintype I] [DecidableEq I] {C : Code I} {W q D B : ℕ}

theorem prob_half (f : (I → Bool) → Bool) :
    prob (1/2) f = 𝔼 x, flag (f x = true) := by
  have hw (x : I → Bool) : weight (1/2) x = ((2:ℝ)^(Fintype.card I))⁻¹ := by
    have h (b : Bool) : mass (1/2) b = (1:ℝ)/2 := by cases b <;> norm_num [mass]
    simp only [weight,h,prod_const,card_univ]
    simp [one_div]
  rw [prob,expand,Fintype.expect_eq_sum_div_card,Fintype.card_fun,Fintype.card_bool,
    Nat.cast_pow,Nat.cast_ofNat,Finset.sum_div]
  refine sum_congr rfl fun x _ => ?_
  rw [hw,div_eq_inv_mul]
  cases hf : f x <;> simp [bit,flag]

def small_event (C : Code I) (W : ℕ) (x : I → Bool) : Prop :=
  ∃ z ∈ low C W, ∀ i, x i = false → z i = 0

theorem mask (z : I → K) :
    (𝔼 x : I → Bool, flag (∀ i, x i = false → z i = 0)) = (1/2:ℝ)^(wt z) := by
  let S := univ.filter (fun i => z i ≠ 0)
  let e := Equiv.piEquivPiSubtypeProd (· ∈ S) (fun _ => Bool)
  let t : S → Bool := fun _ => true
  calc
    _ = 𝔼 q : (S → Bool) × ({x // x ∉ S} → Bool), flag (q.1 = t) := by
      apply Fintype.expect_equiv e
      intro x
      apply congrArg flag
      rw [funext_iff]
      simp [e,t,Equiv.piEquivPiSubtypeProd,Subtype.forall,S]
      grind
    _ = 𝔼 w : S → Bool, flag (w = t) := by
      rw [← Finset.univ_product_univ, Finset.expect_product]
      simp
    _ = _ := by
      rw [Fintype.expect_eq_sum_div_card, Fintype.card_fun, Fintype.card_bool,
        Fintype.card_coe]
      rw [Fintype.sum_eq_single t (fun w hw => by simp [flag, hw])]
      simp [flag,one_div,inv_pow,wt,S]

theorem small_bound (hD : Distance C D) (hB : (low C W).ncard ≤ B) :
    (𝔼 x, flag (small_event C W x)) ≤ B * (1/2:ℝ)^D := by
  let _ : Fintype (low C W) := Fintype.ofFinite _
  refine le_trans ?_ (mul_le_mul_of_nonneg_right
    (Nat.cast_le.mpr hB) (by positivity : 0 ≤ (1/2:ℝ)^D))
  rw [← Set.fintypeCard_eq_ncard]
  apply flag_union_bound _ (fun z : low C W => fun x => ∀ i, x i = false → z.val i = 0)
  · rintro x ⟨z,hz,hx⟩
    exact ⟨⟨z,hz⟩,hx⟩
  intro z
  rw [mask]
  exact pow_le_pow_of_le_one (by norm_num) (by norm_num)
    (Nat.cast_le.mp (hD _ z.property.1.1 z.property.2))

omit [DecidableEq I] in
theorem point (hB : 2 * (low C W).ncard ≤ 2^q) [Fintype (Check I q)] (x : I → Bool) :
    flag (block C x = true) ≤ flag (small_event C W x) +
      (2 * 2^q : ℝ) * 𝔼 a : Check I q, flag (block (reduced C W a) x = true) := by
  have h₀ : 0 ≤ (2 * 2^q : ℝ) * 𝔼 a : Check I q, flag (block (reduced C W a) x = true) :=
    mul_nonneg (by positivity) (expect_nonneg fun _ _ => flag_nonnegative _)
  by_cases hx : block C x = true
  swap
  · simpa [flag,hx] using add_nonneg (flag_nonnegative (small_event C W x)) h₀
  by_cases hs : small_event C W x
  · simp [flag,hx,hs] at h₀ ⊢
    exact h₀
  obtain ⟨z,hz,hn,he⟩ := (block_iff _ _).mp hx
  have hz' : W < wt z := lt_of_not_ge fun h => hs ⟨z,⟨⟨hz,h⟩,hn⟩,he⟩
  rw [flag,ite_eq_left hx,flag,ite_eq_right hs,zero_add,← div_le_iff₀' (by positivity)]
  refine (filter_probability hB hz hz').trans (expect_le_expect ?_)
  exact fun a _ => flag_mono fun h => (block_iff _ _).mpr ⟨z,h,hn,he⟩

theorem conclusion {κ J d e : ℝ} (i : I) (h : Ready C e κ J d)
    (hD : Distance C D) (hB : (light C W).ncard ≤ B) (hq : 2*B ≤ 2^q) :
    (𝔼 x, flag (block C x = true)) ≤
      B * (1/2:ℝ)^D + (2 * 2^q : ℝ) * exp (-(W:ℝ) * e^2 / 36) := by
  let _ := finiteChecks I q
  have hb := low_card hB
  have hg := point (q:=q) ((Nat.mul_le_mul_left 2 hb).trans hq)
  refine le_trans (expect_le_expect fun x _ => hg x) ?_
  rw [expect_add_distrib,← mul_expect,expect_comm]
  refine add_le_add (small_bound hD hb) (mul_le_mul_of_nonneg_left
    (expect_le univ_nonempty ?_) (by positivity))
  intro a _
  rw [← prob_half]
  refine Distance.tail (reduced_distance C W a) (by positivity) h.bias_pos h.bias_le ?_
  exact (block_sub (reduced_le _ _ _) ⟨by linarith [h.bias_pos],by linarith [h.bias_le]⟩).trans
    (h.median i)

end Ramsey.Channel
