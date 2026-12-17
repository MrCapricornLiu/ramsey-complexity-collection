module
public import Ramsey.Signed.Kernel

/-! # Row estimates from the two disjoint subsets expansion -/

@[expose] public section
noncomputable section
open Finset Filter Function
open scoped Classical BigOperators
open Ramsey.Guards (mark mark_of mark_not mark_nonneg mark_and mark_mono mark_union
  mark_all mark_sum avg_product avg_update)
namespace Ramsey.Signed

section
namespace Kernel

variable {r n : ℕ} {ω : Bits r n} (K : Kernel ω)

def refResponse (i : Fin r) (F : Finset (Edge r)) (X Y : Side r n) : ℝ :=
  𝔼 x, (∏ j, K.baseline i j x (Y j)) * rho ω F i X x

def term (i : Fin r) (F : Finset (Edge r)) (X Y : Side r n)
    (S B : Finset (Fin r)) : ℝ :=
  (∏ j ∈ B, K.b i j) * (𝔼 x, K.gain i S Y x * rowWord ω i F B X Y x)

def piece (i : Fin r) (F : Finset (Edge r)) (X Y : Side r n)
    (S : Finset (Fin r)) : ℝ :=
  ∑ B ∈ (univ \ S).powerset, K.term i F X Y S B

theorem term_zero (i : Fin r) (F : Finset (Edge r)) (X Y : Side r n) (S : Finset (Fin r)) :
    K.term i F X Y S ∅ = 𝔼 x, K.gain i S Y x * rho ω F i X x := by
  simp only [term,prod_empty,one_mul,rowWord,mul_one]

theorem ref_abs (i : Fin r) (F : Finset (Edge r)) (X Y : Side r n) :
    |K.refResponse i F X Y| ≤ K.base i Y := by
  refine (avg_abs _).trans (expect_le_expect ?_)
  intro x _
  rw [abs_mul,abs_rho,mul_one,abs_of_nonneg (prod_nonneg fun _ _ => K.baseline_zero _ _ _ _)]

theorem ref_empty (i : Fin r) (X Y : Side r n) :
    K.refResponse i ∅ X Y = K.base i Y := by
  simp [refResponse,rho,base]

theorem ref_expand (i : Fin r) (F : Finset (Edge r)) (X Y : Side r n) :
    K.refResponse i F X Y =
      ∑ S : Finset (Fin r), 2^S.card * K.term i F X Y S ∅ := by
  unfold refResponse baseline
  simp only [prod_one_add,powerset_univ,sum_mul,prod_mul_distrib,prod_const,
    mul_assoc,expect_sum_comm,← mul_expect,term_zero,gain]

theorem base_expand (i : Fin r) (Y : Side r n) :
    K.base i Y = ∑ S : Finset (Fin r), 2^S.card * 𝔼 x, K.gain i S Y x := by
  simp only [base,baseline,prod_one_add,powerset_univ,prod_mul_distrib,prod_const,
    expect_sum_comm,← mul_expect,gain]

end Kernel

end

section
namespace Kernel

variable {r n : ℕ} {ω : Bits r n} (K : Kernel ω)

theorem raw_expand (i : Fin r) (F : Finset (Edge r)) (X Y : Side r n) (x : Fin n) :
    K.unary Y i x * rho ω F i X x =
      ∑ S : Finset (Fin r), 2^S.card * ∑ B ∈ (univ \ S).powerset,
        (∏ j ∈ B, K.b i j) * (K.gain i S Y x * rowWord ω i F B X Y x) := by
  have ht (j) : digit (K.dial i j x (Y j)) =
      2*K.g i j x (Y j) + (1 + K.b i j * cross ω i j x (Y j)) := by
    rw [K.formula]
    ring
  simp only [unary,decode,ctrl,ht]
  rw [prod_add,powerset_univ,sum_mul]
  apply sum_congr rfl
  intro S _
  rw [prod_one_add,mul_sum,sum_mul,mul_sum]
  apply sum_congr rfl
  intro B _
  simp only [prod_mul_distrib,prod_const,gain,rowWord]
  ring

theorem response_expand (i : Fin r) (F : Finset (Edge r)) (X Y : Side r n) :
    K.response i F X Y = ∑ S : Finset (Fin r), 2^S.card * K.piece i F X Y S := by
  simp only [response,raw_expand,expect_sum_comm,← mul_expect,piece,term]

theorem piece_diff (i : Fin r) (F : Finset (Edge r)) (X Y : Side r n)
    (S : Finset (Fin r)) :
    K.piece i F X Y S - K.term i F X Y S ∅ =
      ∑ B ∈ (univ \ S).powerset.erase ∅, K.term i F X Y S B := by
  rw [piece, sum_erase_eq_sub (by simp)]

theorem response_diff (i : Fin r) (F : Finset (Edge r)) (X Y : Side r n) :
    K.response i F X Y - K.refResponse i F X Y =
      ∑ S : Finset (Fin r), 2^S.card *
        (K.piece i F X Y S - K.term i F X Y S ∅) := by
  simp only [response_expand,ref_expand,mul_sub,sum_sub_distrib]

end Kernel

end

section
variable {r n κ : ℕ}

theorem pow_sum (S : Finset (Fin r)) :
    (∑ B ∈ S.powerset, (2:ℝ)^B.card) = (3:ℝ)^S.card := by
  simpa only [prod_const,show (1:ℝ)+2 = 3 by norm_num] using
    (prod_one_add (f:=fun _ => (2:ℝ)) S).symm

theorem pow_sum_all (r : ℕ) :
    (∑ B : Finset (Fin r), (2:ℝ)^B.card) = (3:ℝ)^r := by
  simpa using pow_sum (univ : Finset (Fin r))

theorem pow_sum_hit (J : Finset (Fin r)) (U : Finset (Finset (Fin r))) (hu : ∅ ∉ U) :
    (∑ B ∈ U, if B ⊆ J then (2:ℝ)^B.card else 0) ≤ (3:ℝ)^J.card - 1 := by
  rw [← sum_filter]
  have h : U.filter (fun B => B ⊆ J) ⊆ J.powerset.erase ∅ := by
    intro B hb
    obtain ⟨hb,hs⟩ := mem_filter.mp hb
    exact mem_erase.mpr ⟨fun e => hu (e ▸ hb),mem_powerset.mpr hs⟩
  apply le_trans (sum_le_sum_of_subset_of_nonneg h (by intros; positivity))
  rw [sum_erase_eq_sub (by simp),pow_sum,card_empty,pow_zero]

theorem ternary_scale (s : Scale r n κ) : (3:ℝ)^r ≤ (κ:ℝ)^2 :=
  s.base (by norm_num) (by norm_num)

namespace Kernel

variable {ω : Bits r n} (K : Kernel ω)

theorem b_prod (i : Fin r) (B : Finset (Fin r)) :
    |∏ j ∈ B, K.b i j| ≤ 2^B.card := by
  rw [abs_prod,← prod_const]
  exact prod_le_prod₀ (fun _ _ => abs_nonneg _) (fun _ _ => K.b2 _ _)

theorem gain_bound (i : Fin r) (F : Finset (Edge r)) (X Y : Side r n)
    (S B : Finset (Fin r)) :
    |𝔼 x, K.gain i S Y x * rowWord ω i F B X Y x| ≤ 𝔼 x, K.gain i S Y x := by
  refine (avg_abs _).trans (expect_le_expect ?_)
  intro x _
  rw [abs_mul,abs_rowWord,mul_one,abs_of_nonneg (K.gain_zero _ _ _ _)]

theorem term_bound [NeZero n] (good : Coherent ω κ) (s : Scale r n κ)
    (i : Fin r) (F : Finset (Edge r)) (X Y : Side r n)
    (S B : Finset (Fin r)) (hB : B ⊆ univ \ S) :
    |K.term i F X Y S B| ≤
      (if B ⊆ hits (K.catalog good s F (i,S)) Y then (2:ℝ)^B.card else 0) *
        (𝔼 x, K.gain i S Y x) + (2:ℝ)^B.card * tiny κ 128 := by
  rw [term,abs_mul]
  split
  · refine le_add_of_le_of_nonneg
      (mul_le_mul (K.b_prod _ _) (K.gain_bound _ _ _ _ _ _) (abs_nonneg _) (by positivity)) ?_
    exact mul_nonneg (by positivity) (s.tiny_pos _).le
  · rw [zero_mul,zero_add]
    apply mul_le_mul (K.b_prod _ _) _ (abs_nonneg _) (by positivity)
    exact le_of_not_gt fun h => ‹¬_› (K.into_hits good s hB h)

end Kernel

end

section
namespace Kernel

variable {r n κ : ℕ} {ω : Bits r n} [NeZero n] (K : Kernel ω)

theorem piece_bound (good : Coherent ω κ) (s : Scale r n κ)
    (i : Fin r) (F : Finset (Edge r)) (X Y : Side r n) (S : Finset (Fin r)) :
    |K.piece i F X Y S - K.term i F X Y S ∅| ≤
      ((3:ℝ)^height (K.catalog good s F) Y - 1) * (𝔼 x, K.gain i S Y x)
        + tiny κ 126 := by
  rw [piece_diff]
  apply le_trans (abs_sum_le_sum_abs _ _)
  apply le_trans (sum_le_sum fun B hb => K.term_bound good s i F X Y S B
    (mem_powerset.mp (mem_erase.mp hb).2))
  rw [sum_add_distrib,← sum_mul,← sum_mul]
  apply add_le_add
  · apply mul_le_mul_of_nonneg_right _ (expect_nonneg fun _ _ => K.gain_zero _ _ _ _)
    exact (pow_sum_hit _ _ (notMem_erase _ _)).trans (sub_le_sub
      (pow_le_pow_right₀ (by norm_num) (card_hits_le _ _ _)) le_rfl)
  · have hss : (univ \ S).powerset.erase ∅ ⊆ (univ : Finset (Finset (Fin r))) :=
      subset_univ _
    have h := sum_le_sum_of_subset_of_nonneg (f:=fun B : Finset (Fin r) => (2:ℝ)^B.card)
      hss (by intros; positivity)
    rw [pow_sum_all] at h
    exact s.spend (h.trans (ternary_scale s)) (by decide)

theorem response_bound (good : Coherent ω κ) (s : Scale r n κ)
    (i : Fin r) (F : Finset (Edge r)) (X Y : Side r n) :
    |K.response i F X Y - K.refResponse i F X Y| ≤
      (bump (K.catalog good s F) Y - 1) * K.base i Y := by
  rw [response_diff]
  apply le_trans (abs_sum_le_sum_abs _ _)
  simp only [abs_mul,abs_pow,abs_of_pos (show (0:ℝ) < 2 by norm_num)]
  apply le_trans (sum_le_sum fun S _ => mul_le_mul_of_nonneg_left
    (K.piece_bound good s i F X Y S) (by positivity))
  let c := (3:ℝ)^height (K.catalog good s F) Y - 1
  have he : bump (K.catalog good s F) Y - 1 = c + tiny κ 64 := by
    unfold bump c; ring
  simp only [mul_add,sum_add_distrib,← sum_mul,pow_sum_all,he,add_mul]
  apply add_le_add
  · rw [K.base_expand,mul_sum]
    exact le_of_eq (sum_congr rfl fun _ _ => mul_left_comm _ _ _)
  · exact (s.spend (ternary_scale s) (by decide : 2 + 64 ≤ 126)).trans
      (le_mul_of_one_le_right (s.tiny_pos _).le (K.base_one _ _))

end Kernel

end

section
variable {r n κ : ℕ} {ω : Bits r n} [NeZero n]

theorem Kernel.abs_response (K : Kernel ω) (good : Coherent ω κ) (s : Scale r n κ)
    (i : Fin r) (F : Finset (Edge r)) (X Y : Side r n) :
    |K.response i F X Y| ≤ bump (K.catalog good s F) Y * K.base i Y := by
  have h := K.response_bound good s i F X Y
  have hv := K.ref_abs i F X Y
  have ha := abs_sub_abs_le_abs_sub (K.response i F X Y) (K.refResponse i F X Y)
  linarith

end


end Ramsey.Signed
