module
public import Ramsey.Signed.Response

/-! # Individual Fourier components of the clique-weighted score -/

@[expose] public section
noncomputable section
open Finset Filter Function
open scoped Classical BigOperators
open Ramsey.Guards (mark mark_of mark_not mark_nonneg mark_and mark_mono mark_union
  mark_all mark_sum avg_product avg_update)
namespace Ramsey.Signed

section
theorem prod_close {I : Type} (S : Finset I) (f g : I → ℝ) {a : ℝ} (ha : 1 ≤ a)
    (hg : ∀ i, 0 ≤ g i) (hf : ∀ i, |f i - g i| ≤ (a-1)*g i) :
    |(∏ i ∈ S, f i) - ∏ i ∈ S, g i| ≤ (a^S.card-1) * ∏ i ∈ S, g i := by
  induction S using Finset.induction_on with
  | empty => simp
  | insert i S hi ih =>
    have h₀ := zero_le_one.trans ha
    have hi' : |f i| ≤ a*g i := by
      have h := abs_sub_abs_le_abs_sub (f i) (g i)
      rw [abs_of_nonneg (hg i)] at h
      linarith [hf i]
    have hp : 0 ≤ ∏ j ∈ S, g j := prod_nonneg fun _ _ => hg _
    rw [prod_insert hi,prod_insert hi,card_insert_of_notMem hi,pow_succ]
    rw [show f i * (∏ j ∈ S, f j) - g i * (∏ j ∈ S, g j) =
      f i * ((∏ j ∈ S, f j) - ∏ j ∈ S, g j) + (f i - g i)*(∏ j ∈ S, g j) by ring]
    apply le_trans (abs_add_le _ _)
    rw [abs_mul,abs_mul,abs_of_nonneg hp]
    apply le_trans (add_le_add
      (mul_le_mul hi' ih (abs_nonneg _) (mul_nonneg h₀ (hg i)))
      (mul_le_mul_of_nonneg_right (hf i) hp))
    exact le_of_eq (by ring)

namespace Kernel

variable {r n κ : ℕ} {ω : Bits r n} (K : Kernel ω)

theorem empty_cost_eq (Y : Side r n) :
    cost ω ∅ (K.unary Y) = ∏ i, K.response i ∅ Y Y := by
  simp [cost,response,rho,avg_product (K.unary Y)]

theorem empty_cost [NeZero n] (good : Coherent ω κ) (s : Scale r n κ) (Y : Side r n) :
    |cost ω ∅ (K.unary Y) - K.weight Y| ≤
      ((bump (K.catalog good s ∅) Y)^r - 1)*K.weight Y := by
  rw [K.empty_cost_eq, weight]
  have h (i : Fin r) := K.response_bound good s i ∅ Y Y
  simp only [K.ref_empty] at h
  simpa only [card_univ,Fintype.card_fin] using
    prod_close univ _ _ (bump_ge_one s (K.catalog good s ∅) Y)
      (fun i => (K.base_pos i Y).le) h

end Kernel

end

section
namespace Kernel

variable {r n κ : ℕ} {ω : Bits r n} [NeZero n] (K : Kernel ω)

theorem leaf_bound (good : Coherent ω κ) (s : Scale r n κ) (F M : Finset (Edge r))
    (X Y : Side r n) (i : Fin r) :
    |if i ∈ center M then K.unary Y i (X i) else K.response i F X Y| ≤
      (if i ∈ center M then (κ:ℝ)^2 else 1) * (bump (K.catalog good s F) Y * K.base i Y) := by
  split
  · apply le_trans ((K.unary_bound _ _ _).trans (ternary_scale s))
    exact le_mul_of_one_le_right (sq_nonneg _) (one_le_mul_of_one_le_of_one_le
      (bump_ge_one s _ _) (K.base_one _ _))
  · rw [one_mul]
    exact K.abs_response good s _ _ _ _

theorem peak_bound (good : Coherent ω κ) (s : Scale r n κ) (F M : Finset (Edge r))
    (Y : Side r n) :
    peak ω F M (K.unary Y) ≤
      ((κ:ℝ)^4)^M.card * ((bump (K.catalog good s F) Y)^r * K.weight Y) := by
  apply peak_le
  intro X
  rw [residual,abs_mul,abs_prod,abs_prod]
  simp only [rowSign,abs_spin,prod_const_one,one_mul]
  apply le_trans (prod_le_prod₀ (fun _ _ => abs_nonneg _) (fun i _ => K.leaf_bound good s F M X Y i))
  rw [prod_mul_distrib,prod_mul_distrib,prod_const,card_univ,Fintype.card_fin,
    ← prod_filter,show univ.filter (fun i => i ∈ center M) = center M by ext; simp,prod_const]
  apply mul_le_mul_of_nonneg_right
  · rw [← pow_mul,← pow_mul]
    exact pow_le_pow_right₀ s.k1 (by have := center_card M; omega)
  · exact mul_nonneg (pow_nonneg (zero_le_one.trans (bump_ge_one s _ _)) _) (K.weight_pos _).le

theorem nonempty_cost (good : Coherent ω κ) (s : Scale r n κ) (mat : UniformMatch ω κ)
    (F : Finset (Edge r)) (hs : F ⊆ edges r) (hf : F.Nonempty) (Y : Side r n) :
    |cost ω F (K.unary Y)| ≤ (tiny κ 252)^(chosen F).card *
      ((bump (K.catalog good s F) Y)^r * K.weight Y) := by
  apply le_trans (mat F hs hf (K.ctrl Y))
  apply le_trans (mul_le_mul_of_nonneg_right (K.peak_bound good s F (chosen F) Y)
    (pow_nonneg (s.tiny_pos _).le _))
  rw [mul_right_comm,← mul_pow,show (256:ℕ) = 4+252 by decide,s.pay]

end Kernel

end

section
namespace Kernel

variable {r n κ : ℕ} {ω : Bits r n} (K : Kernel ω)

def norm : ℝ := 𝔼 Y, density ω K.weight Y

def part (F : Finset (Edge r)) : ℝ :=
  𝔼 Y, mark (YOK ω Y) * cost ω F (K.unary Y)

variable [NeZero n]

theorem norm_pos (nbr : Neighbor ω κ) (s : Scale r n κ) : 0 < K.norm :=
  density_pos nbr s (K.smooth s)

theorem part_empty (coh : Coherent ω κ) (nbr : Neighbor ω κ) (s : Scale r n κ) :
    |K.part ∅ - K.norm| ≤ tiny κ 32 * K.norm := by
  have h (Y : Side r n) :
      |mark (YOK ω Y) * cost ω ∅ (K.unary Y) - density ω K.weight Y| ≤
      (bump (K.catalog coh s ∅) Y)^r * density ω K.weight Y - density ω K.weight Y := by
    unfold density
    rw [← mul_sub,abs_mul,abs_of_nonneg (mark_nonneg _)]
    apply le_trans (mul_le_mul_of_nonneg_left (K.empty_cost coh s Y) (mark_nonneg _))
    exact le_of_eq (by ring)
  rw [part,norm,← expect_sub_distrib]
  apply le_trans ((avg_abs _).trans (expect_le_expect fun Y _ => h Y))
  rw [expect_sub_distrib]
  have ht := bump_avg nbr s (K.smooth s) (K.catalog coh s ∅)
  linarith

theorem part_nonempty (coh : Coherent ω κ) (nbr : Neighbor ω κ)
    (s : Scale r n κ) (mat : UniformMatch ω κ)
    (F : Finset (Edge r)) (hs : F ⊆ edges r) (hf : F.Nonempty) :
    |K.part F| ≤ (tiny κ 252)^(chosen F).card * ((1 + tiny κ 32)*K.norm) := by
  have h (Y : Side r n) :
      |mark (YOK ω Y) * cost ω F (K.unary Y)| ≤
      (tiny κ 252)^(chosen F).card *
        ((bump (K.catalog coh s F) Y)^r * density ω K.weight Y) := by
    rw [abs_mul,abs_of_nonneg (mark_nonneg _)]
    apply le_trans (mul_le_mul_of_nonneg_left (K.nonempty_cost coh s mat F hs hf Y)
      (mark_nonneg _))
    unfold density
    exact le_of_eq (by ring)
  rw [part]
  apply le_trans ((avg_abs _).trans (expect_le_expect fun Y _ => h Y))
  rw [← mul_expect]
  exact mul_le_mul_of_nonneg_left (bump_avg nbr s (K.smooth s) _) (pow_nonneg (s.tiny_pos _).le _)

end Kernel

end

section
variable {r n : ℕ} {ω : Bits r n}

abbrev CrossWeight (r n : ℕ) := Fin r → Fin r → Fin n → Fin n → ℝ

def evaluate (v : CrossWeight r n) (X Y : Side r n) : ℝ :=
  ∏ i, ∏ j, v i j (X i) (Y j)

/-- Clique indicator on both sides, with the first side normalized by
its expected density. -/
def score (ω : Bits r n) (v : CrossWeight r n) : ℝ :=
  2^(edges r).card * 𝔼 Y, mark (YOK ω Y) * 𝔼 X, mark (XOK ω X) * evaluate v X Y

namespace Kernel

variable (K : Kernel ω)

def entry : CrossWeight r n := fun i j x y => digit (K.dial i j x y)

theorem score_expand : score ω K.entry = ∑ F ∈ (edges r).powerset, K.part F := by
  have h (Y : Side r n) : 2^(edges r).card *
      (𝔼 X, mark (XOK ω X) * evaluate K.entry X Y) =
      ∑ F ∈ (edges r).powerset, cost ω F (K.unary Y) := by
    rw [mul_expect]
    simp only [← mul_assoc,← x_product,prod_one_add,sum_mul,expect_sum_comm]
    rfl
  unfold score
  rw [mul_expect]
  simp only [mul_left_comm ((2:ℝ)^(edges r).card) (mark _),h,mul_sum,expect_sum_comm,part]

end Kernel

end


end Ramsey.Signed
