module
public import Ramsey.Unary.Random

@[expose] public section
/-! # Bernoulli random graphs at arbitrary real edge probabilities

We sum over the whole array, including the coordinates ignored by
`rand`. For an edge probability given by a uniform finite experiment,
the resulting graph law agrees on every event. Continuous bounds for
these experiments then pass to all probabilities in the unit interval.
-/
noncomputable section
open Finset Filter
open scoped Classical BigOperators Topology
namespace Ramsey.Unary

variable {ι V Ω : Type} [Fintype V] [LinearOrder V] {p : ℝ}

/-- Independent Bernoulli samples on the array of ordered pairs.
Only the strictly upper triangular entries enter the graph. -/
def probability (p : ℝ) (E : (V → V → Prop) → Prop) : ℝ :=
  ∑ g : V × V → Bool, (∏ x, if g x then p else 1-p) *
    flag (E (rand (fun b => b = true) g))

theorem probability_nonneg (hp : 0 ≤ p) (hp1 : p ≤ 1) (E : (V → V → Prop) → Prop) :
    0 ≤ probability p E := by
  refine sum_nonneg fun g _ => mul_nonneg (prod_nonneg fun x _ => ?_) ?_
  · split
    · exact hp
    · exact sub_nonneg.mpr hp1
  · unfold flag
    split <;> norm_num

theorem probability_true (p : ℝ) : probability (V := V) p (fun _ => True) = 1 := by
  let m (_ : V × V) (b : Bool) := if b then p else 1-p
  have hm (x) : ∑ b, m x b = 1 := by simp [m]
  simp only [probability,flag,ite_true,mul_one]
  rw [← Fintype.prod_sum (κ := fun _ : V × V => Bool) m]
  simp only [hm,prod_const_one]

theorem probability_continuous (E : (V → V → Prop) → Prop) :
    Continuous (fun p => probability p E) := by
  unfold probability
  refine continuous_finsetSum _ fun g _ =>
    (continuous_finsetProd _ fun x _ => ?_).mul continuous_const
  cases g x <;> simp <;> fun_prop

section Finite

variable [Fintype Ω] [Nonempty Ω]

/-- Probability of any given array of outcomes of a finite edge test. -/
private theorem pattern_mass (P : Ω → Prop) (b : V × V → Bool) :
    (∏ x, if b x then rate P else 1-rate P) =
      𝔼 g : V × V → Ω, flag ((fun x => decide (P (g x))) = b) := by
  have he (c : Bool) :
      (if c then rate P else 1-rate P) = 𝔼 y, flag (decide (P y) = c) := by
    cases c
    · have h (y : Ω) : flag (decide (P y) = false) = 1 - flag (P y) := by
        by_cases hy : P y <;> simp [flag,hy]
      simp_rw [h]
      rw [expect_sub_distrib,Fintype.expect_const]
      rfl
    · simp [rate]
  have ha (g : V × V → Ω) : flag ((fun x => decide (P (g x))) = b) =
      ∏ x, flag (decide (P (g x)) = b x) := by
    have hf (Q : V × V → Prop) : flag (∀ x, Q x) = ∏ x, flag (Q x) := by
      simp only [flag,Fintype.prod_ite_zero,prod_const_one]
      split_ifs <;> rfl
    rw [funext_iff,hf]
  simp_rw [he,ha,Fintype.expect_eq_sum_div_card]
  rw [prod_div_distrib,Fintype.prod_sum,prod_const,card_univ,Fintype.card_fun,Nat.cast_pow]

/-- The finite sampling model and Bernoulli product law agree on every event. -/
theorem probability_rate (P : Ω → Prop) (E : (V → V → Prop) → Prop) :
    probability (rate P) E = 𝔼 g : V × V → Ω, flag (E (rand P g)) := by
  simp_rw [probability,pattern_mass P,expect_mul]
  rw [← expect_sum_comm]
  refine expect_congr rfl fun g _ => ?_
  let b (x) := decide (P (g x))
  have he : rand (fun c => c = true) b = rand P g := by
    funext v u
    simp [b,rand]
  rw [Fintype.sum_eq_single b]
  · rw [he]
    simp [b,flag]
  · intro c hc
    simp [flag,show (fun x => decide (P (g x))) ≠ c from hc.symm]

end Finite

/-- The first ⌊p(n+1)⌋ labels of Fin (n+1) have density tending to p. -/
private theorem finite_approximation (hp : 0 ≤ p) (hp1 : p ≤ 1) :
    ∃ P : ∀ n : ℕ, Fin (n+1) → Prop, Tendsto (fun n => rate (P n)) atTop (𝓝 p) := by
  let m (n : ℕ) := ⌊p * ((n:ℝ)+1)⌋₊
  let P (n : ℕ) (i : Fin (n+1)) := i.val < m n
  have hm (n : ℕ) : (m n : ℝ) ≤ p * ((n:ℝ)+1) := Nat.floor_le (by positivity)
  have hrate (n : ℕ) : rate (P n) = (m n:ℝ) / ((n:ℝ)+1) := by
    have hmn : m n ≤ n+1 := by
      have h := (hm n).trans (mul_le_of_le_one_left (by positivity) hp1)
      exact_mod_cast h
    have hc : (univ.filter (fun i : Fin (n+1) => i.val < m n)).card = m n := by
      rw [← Fintype.card_subtype]
      exact Fintype.card_fin_lt_of_le hmn
    rw [rate,Fintype.expect_eq_sum_div_card,Fintype.card_fin,Nat.cast_add,Nat.cast_one]
    congr 1
    rw [← hc,← sum_boole]
    refine sum_congr rfl fun i _ => ?_
    by_cases hi : i.val < m n <;> simp [flag,P,hi]
  have hl : Tendsto (fun n : ℕ => p - 1/((n:ℝ)+1)) atTop (𝓝 p) := by
    simpa using (tendsto_const_nhds (x := p)).sub tendsto_one_div_add_atTop_nhds_zero_nat
  refine ⟨P,tendsto_of_tendsto_of_tendsto_of_le_of_le hl tendsto_const_nhds ?_ ?_⟩
  · intro n
    dsimp only
    rw [hrate,sub_le_iff_le_add,← add_div,le_div_iff₀ (by positivity)]
    exact (Nat.lt_floor_add_one _).le
  · intro n
    dsimp only
    rw [hrate,div_le_iff₀ (by positivity)]
    exact hm n

/-- Transfer a continuous upper bound for uniform finite tests to an
arbitrary real edge probability, including both endpoints. -/
theorem probability_le_of_finite (hp : 0 ≤ p) (hp1 : p ≤ 1)
    (E : (V → V → Prop) → Prop) (B : ℝ → ℝ) (hB : Continuous B)
    (h : ∀ (n : ℕ) (P : Fin (n+1) → Prop),
      (𝔼 g : V × V → Fin (n+1), flag (E (rand P g))) ≤ B (rate P)) :
    probability p E ≤ B p := by
  obtain ⟨P,hP⟩ := finite_approximation hp hp1
  refine le_of_tendsto_of_tendsto' (((probability_continuous E).tendsto p).comp hP)
    ((hB.tendsto p).comp hP) fun n => ?_
  simp only [Function.comp_apply,probability_rate]
  exact h n (P n)

/-- Bound the probability of failing some common-neighborhood requirement. -/
theorem many_probability [Fintype ι] (hp : 0 ≤ p) (hp1 : p ≤ 1)
    (A : ι → V → Prop) (a w D : ℕ) (hA : ∀ i, a ≤ (univ.filter (A i)).card) :
    probability p (fun R => ¬ Many R A w D) ≤
      loss (Fintype.card V) (Fintype.card ι) w
        (Real.exp ((D:ℝ) - ((a-w:ℕ):ℝ) * p^w / 2)) := by
  apply probability_le_of_finite hp hp1 _ (fun x =>
    loss (Fintype.card V) (Fintype.card ι) w (Real.exp ((D:ℝ) - ((a-w:ℕ):ℝ) * x^w / 2)))
  · unfold loss
    fun_prop
  · exact fun _ P => rand_many P A a w D hA

/-- First moment for k-cliques with arbitrary real edge probability. -/
theorem clique_probability (hp : 0 ≤ p) (hp1 : p ≤ 1) (k : ℕ) :
    probability (V := V) p (fun R => hasClique R k) ≤
      (Fintype.card V : ℝ)^k * p^(k.choose 2) := by
  apply probability_le_of_finite hp hp1 _ (fun x => (Fintype.card V : ℝ)^k * x^(k.choose 2))
  · fun_prop
  · exact fun _ P => rand_clique (V := V) P k

end Ramsey.Unary
