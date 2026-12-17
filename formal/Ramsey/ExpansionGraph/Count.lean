module
public import Ramsey.ExpansionGraph.Support

/-! # Independent random ports, binomial bounds, and the geometric sum -/

@[expose] public section
noncomputable section
open Finset Filter Function
open scoped Classical BigOperators
namespace Ramsey.ExpansionGraph

section
def ind (P : Prop) : ℝ := if P then 1 else 0

theorem ind_true {P : Prop} (h : P) : ind P = 1 := ite_eq_left h

theorem ind_false {P : Prop} (h : ¬ P) : ind P = 0 := ite_eq_right h

theorem ind_nn (P : Prop) : 0 ≤ ind P := by unfold ind; split <;> norm_num

theorem ind_prod {I : Type} (A : Finset I) (f : I → Prop) :
    ind (∀ i ∈ A, f i) = ∏ i ∈ A, ind (f i) := by
  by_cases h : ∀ i ∈ A, f i
  · rw [ind_true h]
    exact (prod_eq_one fun _ hi => ind_true (h _ hi)).symm
  rw [ind_false h]
  push Not at h
  obtain ⟨i,hi,hn⟩ := h
  exact (prod_eq_zero hi (ind_false hn)).symm

theorem uniform_mul {I V : Type} [Fintype I] [DecidableEq I] [Fintype V] (f : I → V → ℝ) :
    (𝔼 x : I → V, ∏ i, f i (x i)) = ∏ i, 𝔼 y, f i y := by
  simp only [Fintype.expect_eq_sum_div_card,prod_div_distrib,Fintype.prod_sum,
    Fintype.card_fun,Nat.cast_pow,prod_const,card_univ]

theorem uniform_subset {I V : Type} [Fintype I] [DecidableEq I] [Fintype V] [Nonempty V]
    (A : Finset I) (f : V → ℝ) :
    (𝔼 x : I → V, ∏ i ∈ A, f (x i)) = (𝔼 y, f y)^A.card := by
  let g (i : I) (v : V) := if i ∈ A then f v else 1
  have h (x : I → V) : (∏ i ∈ A, f (x i)) = ∏ i, g i (x i) := by
    unfold g
    rw [← prod_filter,show univ.filter (fun i => i ∈ A) = A by ext; simp]
  have he (i : I) : (𝔼 v, g i v) = if i ∈ A then 𝔼 v, f v else 1 := by
    by_cases hi : i ∈ A <;> simp [g,hi]
  simp_rw [h,uniform_mul g,he]
  rw [← prod_filter,show univ.filter (fun i => i ∈ A) = A by ext; simp,prod_const]

variable {P H : Type} [Fintype P] [Fintype H] [Nonempty H]

omit [Nonempty H] in
theorem uniform_one (B : Finset H) : (𝔼 h, ind (h ∈ B)) = B.card / (Fintype.card H : ℝ) := by
  rw [Fintype.expect_eq_sum_div_card]
  have he (h : H) : ind (h ∈ B) = if h ∈ B then (1:ℝ) else 0 := by
    by_cases hh : h ∈ B <;> simp [ind,hh]
  simp_rw [he]
  rw [← sum_filter,show univ.filter (fun h => h ∈ B) = B by ext; simp,
    sum_const,nsmul_eq_mul,mul_one]

theorem uniform_inside (A : Finset P) (B : Finset H) :
    (𝔼 E : P → Fin 16 → H, ind (Inside E A B)) =
      (B.card / (Fintype.card H : ℝ))^(16*A.card) := by
  have he (E : P → Fin 16 → H) :
      ind (Inside E A B) = ∏ p ∈ A, ∏ j, ind (E p j ∈ B) := by
    unfold Inside
    rw [ind_prod]
    exact prod_congr rfl fun p _ => by simpa using ind_prod univ (fun j => E p j ∈ B)
  simp_rw [he]
  rw [uniform_subset A (fun u : Fin 16 → H => ∏ j, ind (u j ∈ B))]
  rw [uniform_subset univ (fun h => ind (h ∈ B)),uniform_one,card_univ,
    Fintype.card_fin,pow_mul]

end

section
theorem choose_cost (n a : ℕ) (ha : 0 < a) :
    (n.choose a : ℝ) ≤ (3*(n:ℝ)/a)^a := by
  by_cases h : n < a
  · rw [Nat.choose_eq_zero_of_lt h,Nat.cast_zero]
    positivity
  have hn : 0 < n := lt_of_lt_of_le ha (le_of_not_gt h)
  let x := (a:ℝ)/n
  have hx : 0 < x := by unfold x; positivity
  have h₀ : x^a * n.choose a ≤ (x+1)^n := by
    rw [add_pow]
    apply le_trans _ (single_le_sum (f:=fun m => x^m * (1:ℝ)^(n-m) * n.choose m)
      (fun _ _ => by positivity) (mem_range.mpr (show a < n+1 by omega)))
    simp
  have h₁ : (x+1)^n ≤ (3:ℝ)^a := by
    apply le_trans (pow_le_pow_left₀ (by positivity) (Real.add_one_le_exp x) n)
    have he : (n:ℝ)*x = a*1 := by unfold x; field_simp
    rw [← Real.exp_nat_mul,he,Real.exp_nat_mul]
    exact pow_le_pow_left₀ (Real.exp_pos _).le (by linarith [Real.exp_one_lt_d9]) _
  apply le_of_mul_le_mul_left _ (pow_pos hx a)
  apply le_trans (h₀.trans h₁)
  rw [← mul_pow,show x * (3*(n:ℝ)/a) = 3 by unfold x; field_simp]

theorem one_factor {a c : ℝ} (ha : 0 < a) (hc : 0 < c) (hs : 256*a ≤ c) :
    (3*(48*c)/a) * (3*c/(9*a))^9 * (9*a/c)^16 ≤ 1/4 := by
  have he : (3*(48*c)/a) * (3*c/(9*a))^9 * (9*a/c)^16 =
      (144*3^23) * (a/c)^6 := by
    field_simp
    ring
  rw [he]
  have hr : a/c ≤ 1/256 := by rw [div_le_div_iff₀ hc (by norm_num)]; linarith
  apply le_trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hr 6) (by positivity))
  norm_num

end

section
theorem union_term {k c a : ℕ} (hk : k ≤ 48*c) (ha : 0 < a) (hs : 256*a ≤ c) :
    (k.choose a : ℝ) * (c.choose (9*a) : ℝ) * (((9*a:ℕ):ℝ)/c)^(16*a) ≤ (1/4:ℝ)^a := by
  have hc : 0 < c := by omega
  have hk' : (k:ℝ) ≤ 48*c := by exact_mod_cast hk
  have h₁ : (k.choose a : ℝ) ≤ (3*(48*(c:ℝ))/a)^a := by
    apply le_trans (choose_cost k a ha)
    exact pow_le_pow_left₀ (by positivity)
      (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hk' (by norm_num)) (by positivity)) _
  have h₂ := choose_cost c (9*a) (by omega)
  apply le_trans (mul_le_mul_of_nonneg_right
    (mul_le_mul h₁ h₂ (by positivity) (by positivity)) (by positivity))
  rw [Nat.cast_mul,Nat.cast_ofNat,pow_mul _ 9 a,pow_mul _ 16 a,← mul_pow,← mul_pow]
  exact pow_le_pow_left₀ (by positivity)
    (one_factor (by positivity) (by positivity) (by exact_mod_cast hs)) _

theorem total_terms (R : ℕ) : (∑ i ∈ range R, (1/4:ℝ)^(i+1)) < 1 := by
  simp only [pow_succ,← sum_mul]
  have hs := geom_sum_mul_neg (1/4:ℝ) R
  have hp : 0 ≤ (1/4:ℝ)^R := by positivity
  linarith

end



end Ramsey.ExpansionGraph
