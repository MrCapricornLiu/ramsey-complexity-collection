module
public import Ramsey.Window.Weighted
public import Ramsey.Window.Light

/-! # Weighted averages for arbitrary nonnegative real costs -/

@[expose] public section
noncomputable section
open scoped Classical BigOperators
open Finset
namespace Ramsey.Window.Weighted
open Channel (K)
open Parity (Point Func V V_mono)
open LightProof (delta shift shift_inv shift_comm delta_apply delta_degree wt_delta wt_sum)

variable {I : Type} [Fintype I] [DecidableEq I]

omit [DecidableEq I] in
lemma triangle {w : Point I → ℝ} (hw : ∀ x, 0 ≤ w x) (f g h : Func I) :
    err w f h ≤ err w f g + err w g h := by
  unfold err
  rw [← sum_add_distrib]
  apply sum_le_sum
  intro x _
  have := hw x
  split_ifs <;> simp_all

lemma mean (w : Point I → ℝ) (f : Func I) :
    ∑ a : Point I, err w f (delta a f) = (wt f:ℝ) * ∑ x, w x := by
  unfold err
  rw [sum_comm, mul_sum]
  refine Finset.sum_congr (by ext; simp) ?_
  intro x _
  rw [wt_sum, Nat.cast_sum, sum_mul]
  apply Fintype.sum_bijective _ (shift_inv x).bijective
  intro a
  rw [delta_apply, shift_comm a x]
  by_cases h : f (shift x a) = 0 <;> simp [h]

lemma select (w : Point I → ℝ) (f : Func I) :
    ∃ a, (Fintype.card (Point I):ℝ) * err w f (delta a f) ≤ (wt f:ℝ) * ∑ x, w x := by
  have h : (∑ a, (Fintype.card (Point I):ℝ) * err w f (delta a f)) ≤
      ∑ _a : Point I, (wt f:ℝ) * ∑ x, w x := by
    rw [← mul_sum, mean, sum_const, card_univ, nsmul_eq_mul]
  obtain ⟨a, _, ha⟩ := exists_le_of_sum_le univ_nonempty h
  exact ⟨a, ha⟩

theorem approximate {w : Point I → ℝ} (hw : ∀ x, 0 ≤ w x)
    {r k : ℕ} {f : Func I} (hf : f ∈ V I (r + k)) :
    ∃ g ∈ V I r, (Fintype.card (Point I):ℝ) * err w f g ≤
      (2 ^ k - 1) * (wt f:ℝ) * ∑ x, w x := by
  have hs : 0 ≤ ∑ x, w x := sum_nonneg fun x _ => hw x
  induction k generalizing f with
  | zero => exact ⟨f, hf, by simp [err]⟩
  | succ k ih =>
    obtain ⟨a, ha⟩ := select w f
    obtain ⟨g, hg, he⟩ := ih (delta_degree a hf)
    have hpow : 0 ≤ (2:ℝ)^k - 1 := sub_nonneg.mpr (one_le_pow₀ (by norm_num))
    refine ⟨g, hg, ?_⟩
    calc
      _ ≤ (Fintype.card (Point I):ℝ) * (err w f (delta a f) + err w (delta a f) g) :=
        mul_le_mul_of_nonneg_left (triangle hw _ _ _) (by positivity)
      _ ≤ (wt f:ℝ) * (∑ x, w x) + (2 ^ k - 1) * (wt (delta a f):ℝ) * ∑ x, w x := by
        rw [mul_add]
        exact add_le_add ha he
      _ ≤ (wt f:ℝ) * (∑ x, w x) + (2 ^ k - 1) * (2 * (wt f:ℝ)) * ∑ x, w x := by
        gcongr
        exact_mod_cast wt_delta a f
      _ = _ := by rw [pow_succ]; ring

lemma predict {w : Point I → ℝ} (hw : ∀ x, 0 ≤ w x)
    {r k : ℕ} {f : Func I} (hf : f ∈ V I (r + k))
    (hsmall : 16 * 2 ^ k * wt f ≤ Fintype.card (Point I)) :
    ∃ g ∈ V I r, 16 * err w f g ≤ ∑ x, w x := by
  obtain ⟨g,hg,he⟩ := approximate hw hf
  refine ⟨g,hg,?_⟩
  have hs : 0 ≤ ∑ x, w x := sum_nonneg fun x _ => hw x
  have hc : 0 < (Fintype.card (Point I):ℝ) := by exact_mod_cast Fintype.card_pos
  apply le_of_mul_le_mul_left _ hc
  calc
    _ = 16 * ((Fintype.card (Point I):ℝ) * err w f g) := by ring
    _ ≤ 16 * ((2^k-1) * (wt f:ℝ) * ∑ x, w x) := mul_le_mul_of_nonneg_left he (by norm_num)
    _ = 16 * (2^k-1) * (wt f:ℝ) * ∑ x, w x := by ring
    _ ≤ 16 * 2^k * (wt f:ℝ) * ∑ x, w x := by gcongr; linarith
    _ ≤ _ := mul_le_mul_of_nonneg_right (by exact_mod_cast hsmall) hs

lemma room {n : ℕ} (hn : 64 ≤ n) : 32 * (16 * (n + 1)) ^ 4 ≤ 2 ^ n := by
  induction n, hn using Nat.le_induction with
  | base => norm_num
  | succ n hn ih =>
    have h : 8 * (16 * (n + 1 + 1)) ≤ 9 * (16 * (n + 1)) := by omega
    have hpow := Nat.pow_le_pow_left h 4
    rw [mul_pow 8, mul_pow 9] at hpow
    rw [pow_succ 2 n]
    omega

theorem solution : Goal := by
  intro m hm I _ _ hc r hr A
  have hb : 16 * (2 * m ^ 4 + 1) ≤ 2 ^ (m / 16) := by
    have h : 32 * (m + 1) ^ 4 ≤ 2 ^ (m / 16) := by
      refine le_trans ?_ (room (show 64 ≤ m / 16 by omega))
      exact Nat.mul_le_mul_left 32 (Nat.pow_le_pow_left (by omega) 4)
    rw [show (m + 1) ^ 4 = m ^ 4 + 4*m^3 + 6*m^2 + 4*m + 1 by ring] at h
    omega
  have hcard : Fintype.card (Point I) = 2 ^ (2*m) := by
    change Fintype.card (I → Bool) = _
    rw [Fintype.card_fun, Fintype.card_bool, hc]
  have hs (f) (hf : f ∈ A) : 16 * 2^(m-m/16) * wt f ≤ Fintype.card (Point I) := by
    calc
      _ ≤ 16 * 2^(m-m/16) * (2*(2^m*m^4)+2^m) := Nat.mul_le_mul_left _ hf.2
      _ = 16 * (2*m^4+1) * 2^(m-m/16+m) := by rw [pow_add]; ring
      _ ≤ 2^(m/16) * 2^(m-m/16+m) := Nat.mul_le_mul_right _ hb
      _ = _ := by rw [hcard,← pow_add,show m/16 + (m-m/16+m) = 2*m by omega]
  have hv (f) (hf : f ∈ A) : f ∈ V I (m/16 + (m-m/16)) :=
    V_mono I (show r ≤ m/16 + (m-m/16) by omega) hf.1
  constructor
  · have ht := (LightProof.budgets (show 528 ≤ m by omega)).2
    have ha := LightProof.length_bound hc ht
    rw [show Fintype.card I / 32 = m/16 by omega] at ha
    exact (LightProof.count_predictable (r:=m/16) (t:=2*m+1) (by omega) A
      (fun f hf => LightProof.predictable_of_weight (hv f hf) (hs f hf))).trans
        (Nat.pow_le_pow_right (by norm_num) ha)
  exact fun f hf w hw => predict hw (hv f hf) (hs f hf)

end Ramsey.Window.Weighted
