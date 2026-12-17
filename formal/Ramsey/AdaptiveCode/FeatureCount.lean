module
public import Ramsey.AdaptiveCode.FeatureCountGoal
public import Ramsey.AdaptiveCode.PatternChoose

/-! # Dimension of low-degree scalar features

Counting formal monomials suffices even when evaluation identifies many
of them. For a linear number of features, the degree denominator can be
chosen independently of the field and domain, uniformly for every m.
-/

@[expose] public section
noncomputable section
open Filter Finset Module Submodule
open scoped Classical
namespace Ramsey.AdaptiveCode

theorem featureCount : FeatureCountGoal := by
  intro F V ξ _ _ _ z d
  let A := (Finsupp.finite_of_degree_le (σ := ξ) d).toFinset
  have ha (e : ξ →₀ ℕ) : e ∈ A ↔ e.degree ≤ d :=
    (Finsupp.finite_of_degree_le (σ := ξ) d).mem_toFinset
  have hle : featureSpace z d ≤ span F (↑(A.image (rowMonomial z)) : Set (V → F)) := by
    apply span_mono
    rintro f ⟨e, he, rfl⟩
    exact mem_image_of_mem _ ((ha e).mpr he)
  calc
    _ ≤ finrank F (span F (↑(A.image (rowMonomial z)) : Set (V → F))) := finrank_mono hle
    _ ≤ (A.image (rowMonomial z)).card := finrank_span_finset_le_card _
    _ ≤ A.card := card_image_le
    _ ≤ (Fintype.card ξ + d).choose (Fintype.card ξ) :=
      card_exponents_le_choose A fun e he => (ha e).mp he
    _ = _ := Nat.choose_symm_add

/-- In the range n ≤ b d, the d-th term of exp(d) accounts for the
factorial in the binomial coefficient. -/
private theorem choose_scaled {n b d : ℕ} (h : n ≤ b*d) : n.choose d ≤ (3*b)^d := by
  have hterm : (d : ℝ)^d / d.factorial ≤ 3^d := by
    calc
      _ ≤ Real.exp (d : ℝ) := Real.pow_div_factorial_le_exp (x := d) (Nat.cast_nonneg d) d
      _ = Real.exp 1 ^ d := by rw [← Real.exp_nat_mul, mul_one]
      _ ≤ _ := pow_le_pow_left₀ (Real.exp_pos _).le Real.exp_one_lt_three.le _
  have hreal : (n.choose d : ℝ) ≤ ((3 : ℝ)*b)^d := by
    calc
      _ ≤ (n : ℝ)^d / d.factorial := Nat.choose_le_pow_div d n
      _ ≤ ((b : ℝ)*d)^d / d.factorial :=
        div_le_div_of_nonneg_right (pow_le_pow_left₀ (by positivity)
          (by exact_mod_cast h) _) (by positivity)
      _ = ((d : ℝ)^d / d.factorial) * (b : ℝ)^d := by rw [mul_pow]; ring
      _ ≤ _ := by
        rw [mul_pow]
        exact mul_le_mul_of_nonneg_right hterm (by positivity)
  exact_mod_cast hreal

/-- Once d is positive, m lies below (d+1)L ≤ 2dL. Degree zero has
only the empty monomial. -/
private theorem choose_degree {n m L C : ℕ} (hL : 0 < L) (hn : n ≤ C*m) :
    (n + m/L).choose (m/L) ≤ (3*(2*C*L+1))^(m/L) := by
  by_cases hz : m/L = 0
  · simp [hz]
  have hm : m ≤ 2*(m/L)*L := by
    have hu : m < (m/L+1)*L := (Nat.div_lt_iff_lt_mul hL).mp (by omega)
    exact hu.le.trans (Nat.mul_le_mul_right L (by omega))
  apply choose_scaled
  calc
    n + m/L ≤ C*(2*(m/L)*L) + m/L := Nat.add_le_add_right (hn.trans (Nat.mul_le_mul_left C hm)) _
    _ = (2*C*L+1)*(m/L) := by ring

/-- Choose L = 2^k · 2^k. Its exponential size absorbs the coefficient
3(2CL+1) into 2^(3k), while 3k ≤ δ k² ≤ δ L. -/
private theorem degree_scale (C : ℕ) (δ : ℝ) (hδ : 0 < δ) :
    ∃ L b : ℕ, 0 < L ∧ 3*(2*C*L+1) ≤ 2^b ∧ (b : ℝ) ≤ δ*L := by
  obtain ⟨n, hn⟩ := exists_nat_gt (3/δ)
  let k := n + 6*C + 3
  let L := 2^k * 2^k
  have hk : k ≤ 2^k := Nat.lt_two_pow_self.le
  have hL : 0 < L := by unfold L; positivity
  refine ⟨L, 3*k, hL, ?_, ?_⟩
  · calc
      _ ≤ (6*C+3)*L := by nlinarith
      _ ≤ k*L := Nat.mul_le_mul_right L (by unfold k; omega)
      _ ≤ 2^k * L := Nat.mul_le_mul_right L hk
      _ = _ := by
        rw [show 3*k = k+(k+k) by omega, Nat.pow_add 2 k (k+k), Nat.pow_add 2 k k]
  · have hdk : (3 : ℝ) ≤ δ*k := by
      rw [mul_comm, ← div_le_iff₀ hδ]
      exact hn.le.trans (by exact_mod_cast (show n ≤ k by unfold k; omega))
    rw [Nat.cast_mul, Nat.cast_ofNat]
    calc
      _ ≤ (δ*k)*k := mul_le_mul_of_nonneg_right hdk (by positivity)
      _ = δ*((k : ℝ)*k) := mul_assoc _ _ _
      _ ≤ _ := mul_le_mul_of_nonneg_left (by exact_mod_cast (Nat.mul_le_mul hk hk)) hδ.le

/-- The denominator is uniform in the number n of features up to C m. -/
theorem featureChoose_all (C : ℕ) (δ : ℝ) (hδ : 0 < δ) :
    ∃ L : ℕ, 0 < L ∧ ∀ m n : ℕ, n ≤ C*m → (n + m/L).choose (m/L) ≤ 2^⌊δ*m⌋₊ := by
  obtain ⟨L,b,hL,hb,hr⟩ := degree_scale C δ hδ
  refine ⟨L,hL,?_⟩
  intro m n hn
  calc
    _ ≤ (3*(2*C*L+1))^(m/L) := choose_degree hL hn
    _ ≤ (2^b)^(m/L) := Nat.pow_le_pow_left hb _
    _ = 2^(b*(m/L)) := (pow_mul _ _ _).symm
    _ ≤ _ := by
      apply Nat.pow_le_pow_right (by decide)
      apply Nat.le_floor
      rw [Nat.cast_mul]
      calc
        _ ≤ (δ*L) * ((m/L : ℕ) : ℝ) := mul_le_mul_of_nonneg_right hr (by positivity)
        _ = δ * ((L : ℝ) * ((m/L : ℕ) : ℝ)) := mul_assoc _ _ _
        _ ≤ δ*m := mul_le_mul_of_nonneg_left (by exact_mod_cast Nat.mul_div_le m L) hδ.le

/-- Uniform dimension bound including the initial values of m. -/
theorem featureRate_all (C : ℕ) (δ : ℝ) (hδ : 0 < δ) :
    ∃ L : ℕ, 0 < L ∧ ∀ m : ℕ,
      ∀ {F V ξ : Type} [Field F] [Fintype V] [Fintype ξ] (z : ξ → V → F),
        Fintype.card ξ ≤ C*m → finrank F (featureSpace z (m/L)) ≤ 2^⌊δ*m⌋₊ := by
  obtain ⟨L,hL,h⟩ := featureChoose_all C δ hδ
  refine ⟨L,hL,?_⟩
  intro m F V ξ _ _ _ z hξ
  exact (featureCount z _).trans (h m _ hξ)

theorem featureRate : FeatureRateGoal := by
  intro C δ hδ
  obtain ⟨L,hL,h⟩ := featureRate_all C δ hδ
  exact ⟨L,hL,Eventually.of_forall h⟩

end Ramsey.AdaptiveCode
