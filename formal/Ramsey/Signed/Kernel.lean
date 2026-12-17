module
public import Ramsey.Signed.Bessel
public import Ramsey.Signed.Uniform

/-! # Decomposable cross weights and their positive baselines -/

@[expose] public section
noncomputable section
open Finset Filter Function
open scoped Classical BigOperators
open Ramsey.Guards (mark mark_of mark_not mark_nonneg mark_and mark_mono mark_union
  mark_all mark_sum avg_product avg_update)
namespace Ramsey.Signed

section
variable {r n κ : ℕ}

/-- All edge weights are scaled by three. At each position one separates
the nonnegative part `1 + 2*g` from a constant times the random sign. -/
structure Kernel (ω : Bits r n) where
  dial : Fin r → Fin r → Fin n → Fin n → Fin 4
  b : Fin r → Fin r → ℝ
  g : Fin r → Fin r → Fin n → Fin n → ℝ
  g0 : ∀ i j x y, 0 ≤ g i j x y
  g1 : ∀ i j x y, g i j x y ≤ 1
  b2 : ∀ i j, |b i j| ≤ 2
  formula : ∀ i j x y,
    digit (dial i j x y) = (1 + 2*g i j x y) + b i j * cross ω i j x y

namespace Kernel

variable {ω : Bits r n} (K : Kernel ω)

def ctrl (Y : Side r n) : Word r n := fun i x j => K.dial i j x (Y j)

def unary (Y : Side r n) : Unary r n := decode (K.ctrl Y)

def baseline (i j : Fin r) (x y : Fin n) : ℝ := 1 + 2*K.g i j x y

def base (i : Fin r) (Y : Side r n) : ℝ :=
  𝔼 x, ∏ j, K.baseline i j x (Y j)

def weight (Y : Side r n) : ℝ := ∏ i, K.base i Y

def gain (i : Fin r) (S : Finset (Fin r)) (Y : Side r n) (x : Fin n) : ℝ :=
  ∏ j ∈ S, K.g i j x (Y j)

def response (i : Fin r) (F : Finset (Edge r)) (X Y : Side r n) : ℝ :=
  𝔼 x, K.unary Y i x * rho ω F i X x

theorem baseline_one (i j : Fin r) (x y : Fin n) : 1 ≤ K.baseline i j x y :=
  le_add_of_nonneg_right (mul_nonneg (by norm_num) (K.g0 _ _ _ _))

theorem baseline_three (i j : Fin r) (x y : Fin n) : K.baseline i j x y ≤ 3 := by
  rw [baseline]
  linarith [K.g1 i j x y]

theorem baseline_zero (i j : Fin r) (x y : Fin n) : 0 ≤ K.baseline i j x y :=
  zero_le_one.trans (K.baseline_one _ _ _ _)

theorem base_one [NeZero n] (i : Fin r) (Y : Side r n) : 1 ≤ K.base i Y := by
  rw [← Fintype.expect_const (ι:=Fin n) (1:ℝ)]
  exact expect_le_expect fun _ _ => one_le_prod₀ fun _ _ => K.baseline_one _ _ _ _

theorem base_pos [NeZero n] (i : Fin r) (Y : Side r n) : 0 < K.base i Y :=
  lt_of_lt_of_le zero_lt_one (K.base_one _ _)

theorem gain_zero (i : Fin r) (S : Finset (Fin r)) (Y : Side r n) (x : Fin n) :
    0 ≤ K.gain i S Y x := prod_nonneg fun _ _ => K.g0 _ _ _ _

theorem abs_gain (i : Fin r) (S : Finset (Fin r)) (Y : Side r n) (x : Fin n) :
    |K.gain i S Y x| ≤ 1 := by
  rw [abs_of_nonneg (K.gain_zero _ _ _ _)]
  exact prod_le_one₀ (fun _ _ => K.g0 _ _ _ _) (fun _ _ => K.g1 _ _ _ _)

end Kernel

end

section
variable {r n κ : ℕ} {ω : Bits r n}

theorem digit_bound (a : Fin 4) : |digit a| ≤ 3 := by
  unfold digit
  split_ifs <;> norm_num

namespace Kernel

variable (K : Kernel ω)

theorem unary_bound (Y : Side r n) (i : Fin r) (x : Fin n) :
    |K.unary Y i x| ≤ (3:ℝ)^r := by
  rw [unary,decode,abs_prod]
  apply le_trans (prod_le_prod₀ (fun _ _ => abs_nonneg _) (fun _ _ => digit_bound _))
  simp

theorem base_ratio (i : Fin r) (Y : Side r n) (j : Fin r) (y : Fin n) :
    K.base i Y ≤ 3 * K.base i (update Y j y) := by
  unfold base
  rw [mul_expect]
  apply expect_le_expect
  intro x _
  have h (k : Fin r) :
      K.baseline i k x (Y k) ≤ (if j = k then 3 else 1) *
        K.baseline i k x (update Y j y k) := by
    by_cases h : j = k
    · rw [ite_eq_left h]
      linarith [K.baseline_three i k x (Y k),K.baseline_one i k x (update Y j y k)]
    · simp [h,update_of_ne (Ne.symm h)]
  simpa only [prod_mul_distrib,Fintype.prod_ite_eq] using
    prod_le_prod₀ (s:=univ) (fun _ _ => K.baseline_zero _ _ _ _) (fun k _ => h k)

theorem weight_pos [NeZero n] (Y : Side r n) : 0 < K.weight Y :=
  prod_pos fun _ _ => K.base_pos _ _

theorem smooth [NeZero n] (s : Scale r n κ) : Smooth K.weight κ := by
  refine ⟨K.weight_pos, ?_⟩
  intro Y j y
  apply le_trans (prod_le_prod₀ (s:=univ) (fun _ _ => (K.base_pos _ _).le)
    (fun i _ => K.base_ratio i Y j y))
  rw [prod_mul_distrib,prod_const,card_univ,Fintype.card_fin]
  exact mul_le_mul_of_nonneg_right (s.base (by norm_num) (by norm_num)) (K.weight_pos _).le

theorem gain_unchanged (i : Fin r) (S : Finset (Fin r)) (Y Y' : Side r n)
    (h : ∀ j ∈ S, Y j = Y' j) : K.gain i S Y = K.gain i S Y' := by
  ext x
  exact prod_congr rfl fun j hj => by rw [h j hj]

def catalog [NeZero n] (good : Coherent ω κ) (s : Scale r n κ)
    (F : Finset (Edge r)) : Catalog r n κ := fun p =>
  { atCol := fun j Y => projections ω κ p.1 F j (K.gain p.1 p.2 Y)
    short := fun j Y => projections_size good s _ _ _ (K.abs_gain _ _ _)
    fixed := fun j Y Y' h => by rw [K.gain_unchanged _ _ _ _ h] }

theorem into_hits [NeZero n] (good : Coherent ω κ) (s : Scale r n κ)
    {F : Finset (Edge r)} {i : Fin r} {X Y : Side r n} {S B : Finset (Fin r)}
    (hB : B ⊆ univ \ S)
    (he : tiny κ 128 < |𝔼 x, K.gain i S Y x * rowWord ω i F B X Y x|) :
    B ⊆ hits (K.catalog good s F (i,S)) Y := by
  intro j hj
  exact mem_hits.mpr ⟨(mem_sdiff.mp (hB hj)).2,projections_mem hj he⟩

end Kernel

end


end Ramsey.Signed
