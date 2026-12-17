module
public import Ramsey.MinimumChallenge
public import Ramsey.FieldNumbers

@[expose] public section

/-! # Uniform constants and actual minima -/

noncomputable section
open Ramsey Filter
namespace BinaryRamsey.Minimum

variable {c x y z : ℝ} {m n a q w : ℕ}

/-- In particular neither an empty set nor an unattained infimum can
satisfy an interval conclusion. -/
theorem between {S : Set ℕ} (lower : ∀ t ∈ S, x ≤ (t:ℝ))
    (mem : n ∈ S) (upper : (n:ℝ) ≤ y) : Between x y S := by
  have hn : S.Nonempty := ⟨n,mem⟩
  have h : IsLeast S (sInf S) := ⟨Nat.sInf_mem hn,fun _ ht => Nat.sInf_le ht⟩
  exact ⟨_,h,lower _ h.1,le_trans (Nat.cast_le.mpr (h.2 mem)) upper⟩

theorem nodes {S : Set ℕ} (hm : 1 ≤ m)
    (lower : ∀ t ∈ S, (2:ℝ)^(c*(m:ℝ)^2) ≤ (t:ℝ))
    (mem : n ∈ S) (upper : n ≤ 3*2^(3*m*m+1)) : Nodes c m S := by
  apply between lower mem
  have ht : n ≤ 2^(6*m^2) := calc
    n ≤ 3*2^(3*m*m+1) := upper
    _ ≤ 2^2*2^(3*m*m+1) := Nat.mul_le_mul_right _ (by decide)
    _ = 2^(2+(3*m*m+1)) := (pow_add _ _ _).symm
    _ ≤ 2^(6*m^2) := Nat.pow_le_pow_right (by decide) (by nlinarith)
  exact_mod_cast ht

theorem degree (hm : 2^23 ≤ m) : (m:ℝ)^2 / 2^15 ≤ (threshold (m/8):ℝ) := by
  have hh : m^2 ≤ 2^15 * threshold (m/8) := by
    unfold threshold
    have h₁ : m ≤ 128 * (m/8/8) := by omega
    have h₂ : m ≤ 256 * (m/8/32+1) := by omega
    nlinarith [Nat.mul_le_mul h₁ h₂]
  rw [div_le_iff₀ (by positivity),mul_comm]
  exact_mod_cast hh

theorem binary_le (hx : 0 ≤ x) : (2:ℝ)^x ≤ Real.exp x := by
  rw [Real.rpow_def_of_pos (by norm_num : (0:ℝ) < 2)]
  exact Real.exp_le_exp.mpr (mul_le_of_le_one_left hx
    (by linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)]))

/-- Absorb the factor four once half the exponent is at least three. -/
theorem absorb_four (hx : 3 ≤ x) (hy : 2*x ≤ y)
    (h : Real.exp y ≤ 4*z) : (2:ℝ)^x ≤ z := by
  have h₄ : (4:ℝ) ≤ Real.exp x := by linarith [Real.add_one_le_exp x]
  have h₁ := (Real.exp_le_exp.mpr hy).trans h
  rw [two_mul,Real.exp_add] at h₁
  apply (binary_le (by linarith : 0 ≤ x)).trans
  nlinarith [mul_le_mul_of_nonneg_right h₄ (Real.exp_pos x).le]

theorem eventually_large (hc : 0 < c) : ∀ᶠ m : ℕ in atTop, 3 ≤ c * (m:ℝ) := by
  obtain ⟨n,hn⟩ := exists_nat_ge (3/c)
  filter_upwards [eventually_ge_atTop n] with m hm
  rw [mul_comm, ← div_le_iff₀ hc]
  exact hn.trans (Nat.cast_le.mpr hm)

def productRate (a : ℕ) : ℝ := 1 / ((a:ℝ) * 2^(72+77*a))
def equationRate (q w : ℕ) : ℝ :=
  (1/(64*(Blocks.constant q:ℝ)))^w / (4*(Blocks.constant q:ℝ)*w)

def rate (a q : ℕ) : ℝ :=
  min (1/2^45) (min (productRate a/2) (equationRate q ((q-1)*a)/2))

theorem rate_pos (ha : 1 ≤ a) (hq : 2 ≤ q) : 0 < rate a q := by
  have hw : 0 < (q-1)*a := Nat.mul_pos (by omega) ha
  unfold rate productRate equationRate Blocks.constant
  simp only [lt_min_iff]
  exact ⟨by positivity,by positivity,by positivity⟩

theorem parity_cost (ha : 1 ≤ a) (hq : 2 ≤ q)
    (h : Real.exp ((m:ℝ)^2/2^45) ≤ z) :
    (2:ℝ)^(rate a q * (m:ℝ)^2) ≤ z := by
  apply (binary_le (mul_nonneg (rate_pos ha hq).le (sq_nonneg _))).trans
  apply le_trans _ h
  apply Real.exp_le_exp.mpr
  rw [div_eq_inv_mul]
  exact mul_le_mul_of_nonneg_right ((min_le_left _ _).trans (by simp)) (sq_nonneg _)

theorem product_cost (hx : 3 ≤ rate a q * (m:ℝ)^2)
    (h : Real.exp ((m:ℝ)^2/((a:ℝ)*2^(72+77*a))) ≤ 4*z) :
    (2:ℝ)^(rate a q * (m:ℝ)^2) ≤ z := by
  apply absorb_four hx _ h
  have hr : rate a q ≤ productRate a/2 :=
    (min_le_right _ _).trans (min_le_left _ _)
  calc
    _ ≤ 2 * (productRate a/2 * (m:ℝ)^2) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hr (sq_nonneg _)) (by norm_num)
    _ = _ := by unfold productRate; ring

theorem equation_cost (hx : 3 ≤ rate a q * (m:ℝ)^2)
    (h : Real.exp (Blocks.exponent m q ((q-1)*a)) ≤ 4*z) :
    (2:ℝ)^(rate a q * (m:ℝ)^2) ≤ z := by
  apply absorb_four hx _ h
  have hr : rate a q ≤ equationRate q ((q-1)*a)/2 :=
    (min_le_right _ _).trans (min_le_right _ _)
  calc
    _ ≤ 2 * (equationRate q ((q-1)*a)/2 * (m:ℝ)^2) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hr (sq_nonneg _)) (by norm_num)
    _ = _ := by unfold equationRate Blocks.exponent; ring

end BinaryRamsey.Minimum
