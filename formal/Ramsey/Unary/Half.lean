module
public import Ramsey.Unary.Range

/-! # The half-density specialization, simultaneous across fields and orders -/
@[expose] public section
noncomputable section
open Real Filter
namespace Ramsey.Unary

variable {V : Type} [Fintype V] {k q : ℕ} {s s' : ℝ} {R : V → V → Prop}

lemma LineBound.weaken [LinearOrder V] {ordered : Bool}
    (h : LineBound R ordered k q s) (hs : s' ≤ s) : LineBound R ordered k q s' := by
  intro F _ n proof
  obtain ⟨h₁,h₂,h₃,h₄⟩ := h F n proof
  exact ⟨hs.trans h₁,hs.trans h₂,hs.trans h₃,h₄⟩

lemma Plain.weaken [LinearOrder V] (h : Plain k q s R) (hs : s' ≤ s) : Plain k q s' R :=
  ⟨h.1,h.2.1.weaken hs,fun F _ C hc => hs.trans (h.2.2 F C hc)⟩

lemma Sorted.weaken (h : Sorted k q s R) (hs : s' ≤ s) : Sorted k q s' R :=
  ⟨h.1,fun o => (h.2 o).weaken hs⟩

private lemma dyadic {m : ℕ} (hm : 1 ≤ m) : density 3 (2^m) (3*m) = 1/2 := by
  unfold density
  push_cast
  have hp : (0:ℝ) < m := by exact_mod_cast (show 0 < m from hm)
  rw [← rpow_natCast_mul (by norm_num : (0:ℝ) ≤ 2),
    show (m:ℝ)*(-3/(3*m)) = -1 by field_simp,
    rpow_neg (by norm_num : (0:ℝ) ≤ 2),rpow_one,one_div]

private lemma log_positions {c : ℝ} (hc : 0 < c) (hc1 : c ≤ 1) :
    ∀ᶠ m : ℕ in atTop, ((3*m:ℕ):ℝ) ≤ ((2^m:ℕ):ℝ)^c := by
  have ht := tendsto_pow_atTop_atTop_of_one_lt (by norm_num : 1 < (2:ℕ))
  filter_upwards [ht.eventually (log_room (c := 0) (z := 1-c) (by linarith)
    (by linarith))] with m hn
  let n : ℕ := 2^m
  have hn' : (2:ℝ) ≤ n := hn.1
  have hp : (0:ℝ) < n := lt_of_lt_of_le (by norm_num) hn'
  have hs : 3072*log ((n:ℝ)+1)*(n:ℝ)^(1-c) ≤ n := by
    simpa only [rpow_zero,mul_one] using hn.2.2
  have hL : (m:ℝ)/2 ≤ log ((n:ℝ)+1) := by
    refine le_trans ?_ (log_le_log hp (by linarith : (n:ℝ) ≤ (n:ℝ)+1))
    unfold n
    rw [Nat.cast_pow, Nat.cast_ofNat,log_pow]
    have he : 1/2 ≤ log 2 := by
      have hu := Room.half_le_log (n := 1) le_rfl
      norm_num at hu ⊢
      exact hu
    linarith [mul_le_mul_of_nonneg_left he (Nat.cast_nonneg (α := ℝ) m)]
  apply le_of_mul_le_mul_right _ (rpow_pos_of_pos hp (1-c))
  rw [← rpow_add hp,add_sub_cancel, rpow_one]
  apply le_trans _ hs
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  push_cast
  linarith [Nat.cast_nonneg (α := ℝ) m]

private lemma large_positions {d : ℝ} (hd : 0 < d) :
    ∀ᶠ m : ℕ in atTop, Large 3 d (3*m) := by
  filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (2/d)),
    eventually_ge_atTop (2:ℕ)] with m hm h2
  have ha := (div_le_iff₀ hd).mp hm
  have h2' : (2:ℝ) ≤ m := by exact_mod_cast h2
  unfold Large
  push_cast
  constructor <;> linarith

private lemma dyadic_cost {γ d : ℝ} (he : γ < d*d/6) :
    ∀ᶠ m : ℕ in atTop,
      ((2^m:ℕ):ℝ)^(γ*((3*m:ℕ):ℝ)) ≤ price 3 d d (2^m) (3*m) := by
  have ht := tendsto_pow_atTop_atTop_of_one_lt (by norm_num : 1 < (2:ℕ))
  have ht' := (tendsto_rpow_atTop (sub_pos.mpr he)).comp
    (tendsto_natCast_atTop_atTop.comp ht)
  filter_upwards [ht'.eventually (eventually_ge_atTop 2),eventually_ge_atTop (1:ℕ)]
    with m hm hm'
  let n : ℕ := 2^m
  let k : ℕ := 3*m
  have h1 : (1:ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by unfold n; exact Nat.one_le_pow _ _ (by decide))
  have hk : (1:ℝ) ≤ k := by exact_mod_cast (show 1 ≤ k by unfold k; omega)
  have hp : (0:ℝ) < n := by linarith
  change (n:ℝ)^(γ*k) ≤ (n:ℝ)^(d*d*k/(2*3))/2
  change 2 ≤ (n:ℝ)^(d*d/6-γ) at hm
  rw [le_div_iff₀ (by norm_num : (0:ℝ)<2)]
  apply le_trans (mul_le_mul_of_nonneg_left hm (rpow_pos_of_pos hp _).le)
  rw [← rpow_add hp]
  apply rpow_le_rpow_of_exponent_le h1
  nlinarith

theorem half : HalfGoal := by
  intro γ hγ h24
  let d := (Real.sqrt (6*γ)+1/2)/2
  have h0 := Real.sq_sqrt (show 0 ≤ 6*γ by positivity)
  have hd : 0 < d := by unfold d; positivity
  have hd' : d < 1/2 := by unfold d; nlinarith
  have he : γ < d*d/6 := by
    have hd2 : Real.sqrt (6*γ) < d := by unfold d at *; linarith
    nlinarith [Real.sqrt_nonneg (6*γ)]
  let c := (1-2*d)/4
  have hc : 0 < c := by unfold c; linarith
  have hsum : d+2*c+d < 1 := by unfold c; linarith
  have ht := tendsto_pow_atTop_atTop_of_one_lt (by norm_num : 1 < (2:ℕ))
  refine ⟨d,hd,hd',?_⟩
  filter_upwards [eventually_ge_atTop (1:ℕ),log_positions hc (by linarith),
    large_positions hd,dyadic_cost he,
    ht.eventually (plain_range 3 d c d (by norm_num) hd hc.le hd (by linarith)),
    ht.eventually (ordered_range 3 d c d (by norm_num) hd hc.le hd hsum)]
    with m hm hlog hl hcost hu ho
  specialize hu _ hl hlog
  specialize ho _ hl hlog
  rw [dyadic hm] at hu ho
  refine le_trans (split_probability (by norm_num) (by norm_num) ?_)
    ((add_le_add hu ho).trans (by ring_nf; exact le_rfl))
  intro R _ _ h
  by_contra! h'
  exact h ⟨h'.1.weaken hcost,h'.2.weaken hcost⟩

end Ramsey.Unary
