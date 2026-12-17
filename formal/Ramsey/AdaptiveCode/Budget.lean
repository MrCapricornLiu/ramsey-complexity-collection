module
public import Ramsey.AdaptiveCode.BudgetGoal

/-! # Bounding the cost of enumerating all embeddings

One number c bounds the logarithms of both the query count and the number
of rows. Although a certificate can have coefficients as large as (h!)^u,
the budget only sees their doubly logarithmic size.
-/
@[expose] public section
noncomputable section
namespace Ramsey.AdaptiveCode

/-- A logarithmic bound on both matrix parameters suffices. -/
theorem budget_le_of_pow {v u h a c : ℕ} (ha : 0 < a) (hc : 0 < c)
    (hv : v ≤ a) (hu : u ≤ 2 ^ c) (hh : h ≤ 2 ^ c) : budget v u h ≤ 16 * (a * c) := by
  have degree : Nat.clog 2 (u * h + 1) ≤ c + c + 1 := by
    apply Nat.clog_le_of_le_pow
    rw [Nat.pow_add_one, Nat.pow_add]
    have hmul := Nat.mul_le_mul hu hh
    have hpos : 0 < 2 ^ c * 2 ^ c := by positivity
    omega
  have coeff : Nat.clog 2 (h.factorial ^ u) ≤ c * h * u := by
    apply Nat.clog_le_of_le_pow
    rw [Nat.pow_mul, Nat.pow_mul]
    exact Nat.pow_le_pow_left ((Nat.factorial_le_pow h).trans (Nat.pow_le_pow_left hh h)) u
  have height : Nat.clog 2 (Nat.clog 2 (h.factorial ^ u)) ≤ c + c + c := by
    apply Nat.clog_le_of_le_pow
    rw [Nat.pow_add, Nat.pow_add]
    exact coeff.trans (Nat.mul_le_mul (Nat.mul_le_mul Nat.lt_two_pow_self.le hh) hu)
  have weight := Nat.mul_le_mul hv (degree.trans (show c + c + 1 ≤ 3 * c by omega))
  rw [Nat.mul_left_comm a 3 c] at weight
  have hscale := Nat.le_mul_of_pos_left c ha
  unfold budget
  omega

variable {r k : ℕ}

/-- The count of embeddings is bounded by the count of all maps. Its
contribution to the exponent is (1 + 256r) times the size of the subdomain. -/
private theorem query_exponents (hr : 16 ≤ r) (hk : k ≤ 2 ^ r) :
    (704 * r + 704 * r) + (1 + (1 + 256 * r) * 2 ^ (256 * r)) + (k + k) ≤ 2 ^ (300 * r) ∧
      256 * r * k ≤ 2 ^ (300 * r) := by
  have hr' : r < 2 ^ r := Nat.lt_two_pow_self
  have hk' : k ≤ 2 ^ (256 * r) := hk.trans (Nat.pow_le_pow_right (by decide) (by omega))
  have he := Nat.mul_le_mul_right (2 ^ (256 * r))
    (show 1 + 256 * r ≤ 257 * 2 ^ r by omega)
  rw [Nat.mul_assoc] at he
  have hf := Nat.mul_le_mul (show 256 * r ≤ 1 + 256 * r by omega) hk'
  have hscale := Nat.le_mul_of_pos_right (2 ^ r) (by positivity : 0 < 2 ^ (256 * r))
  have upper : 2048 * (2 ^ r * 2 ^ (256 * r)) ≤ 2 ^ (300 * r) := by
    rw [show 2048 = (2 : ℕ) ^ 11 by decide, ← Nat.pow_add, ← Nat.pow_add]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  constructor <;> omega

private theorem query_bound (hr : 16 ≤ r) (hk : k ≤ 2 ^ r) :
    (2 ^ (704 * r) * 2 ^ (704 * r)) *
      (2 * (2 * 2 ^ (256 * r)).descFactorial (2 ^ (256 * r))) * (2 ^ k * 2 ^ k) ≤
      2 ^ (2 ^ (300 * r)) := by
  have front (n : ℕ) : 2 * 2 ^ n = 2 ^ (1 + n) := by rw [Nat.pow_add, Nat.pow_one]
  refine (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _
    (Nat.mul_le_mul_left 2 (Nat.descFactorial_le_pow _ _)))).trans ?_
  rw [front, ← Nat.pow_mul, front, ← Nat.pow_add, ← Nat.pow_add, ← Nat.pow_add, ← Nat.pow_add]
  exact Nat.pow_le_pow_right (by decide) (query_exponents hr hk).1

theorem schemeBudget_le {ι T J X σ : Type} [Fintype ι] [Fintype T] [Fintype J]
    [Fintype X] [Fintype σ] [DecidableEq ι] [DecidableEq J] [DecidableEq X]
    (hr : 16 ≤ r) (hk : k ≤ 2 ^ r) (hσ : Fintype.card σ ≤ 2 ^ (1026 * r))
    (hι : Fintype.card ι = k) (hX : Fintype.card X = 2 ^ (256 * r))
    (hJ : Fintype.card J = 2 * 2 ^ (256 * r))
    (hT : Fintype.card T = 2 ^ (704 * r) * 2 ^ (704 * r)) :
    schemeBudget ι T J X σ ≤ 2 ^ (1360 * r) := by
  have hu : Fintype.card ((T × Bool × (X ↪ J)) × Finset ι × Finset ι) ≤ 2 ^ (2 ^ (300 * r)) := by
    simp only [Fintype.card_prod, Fintype.card_bool, Fintype.card_embedding_eq,
      Fintype.card_finset, hι, hX, hJ, hT]
    exact query_bound hr hk
  have hh : Fintype.card (ι → X) ≤ 2 ^ (2 ^ (300 * r)) := by
    rw [Fintype.card_fun, hι, hX, ← Nat.pow_mul]
    exact Nat.pow_le_pow_right (by decide) (query_exponents hr hk).2
  refine (budget_le_of_pow (by positivity) (by positivity) hσ hu hh).trans ?_
  rw [show 16 = (2 : ℕ) ^ 4 by decide, ← Nat.pow_add, ← Nat.pow_add]
  exact Nat.pow_le_pow_right (by decide) (by omega)

variable {m Z p : ℕ}

private theorem total_exponent (hr : 16 ≤ r) (hm : m ≤ 2 ^ r) (hZ : Z ≤ 2 ^ (1024 * r))
    (hp : p ≤ 2 ^ (1360 * r)) :
    m * Z + (1 + p) + m ≤ (2 ^ (704 * r) * 2 ^ (704 * r)) / 2 := by
  have h₁ : m * Z ≤ 2 ^ (1360 * r) := by
    refine (Nat.mul_le_mul hm hZ).trans ?_
    rw [← Nat.pow_add]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  have h₂ : m ≤ 2 ^ (1360 * r) := hm.trans (Nat.pow_le_pow_right (by decide) (by omega))
  have h₃ : 0 < 2 ^ (1360 * r) := by positivity
  have h₄ : 8 * 2 ^ (1360 * r) ≤ 2 ^ (704 * r) * 2 ^ (704 * r) := by
    rw [show 8 = (2 : ℕ) ^ 3 by decide, ← Nat.pow_add, ← Nat.pow_add]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  apply (Nat.le_div_iff_mul_le (by decide : 0 < 2)).mpr
  omega

private theorem probability_of_exponent {t : ℕ} (h : m * Z + (1 + p) + m ≤ t) :
    ((2 ^ m : ℕ) : ℝ) ^ Z * (2 * (2 : ℝ) ^ p * (1/2 : ℝ) ^ t) ≤
      1 / ((2 ^ m : ℕ) : ℝ) := by
  rw [Nat.cast_pow, Nat.cast_ofNat, ← pow_mul, div_pow, one_pow, mul_one_div, ← mul_div_assoc]
  apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
  rw [one_mul]
  simpa only [pow_add, pow_one] using pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) h

/-- After the union bound, the remaining failure probability is at most
the reciprocal of the number of vertices. -/
theorem budget_probability (hr : 16 ≤ r) (hm : m ≤ 2 ^ r) (hZ : Z ≤ 2 ^ (1024 * r))
    (hp : p ≤ 2 ^ (1360 * r)) :
    ((2 ^ m : ℕ) : ℝ) ^ Z *
      (2 * (2 : ℝ) ^ p * (1/2 : ℝ) ^ ((2 ^ (704 * r) * 2 ^ (704 * r) : ℕ) / 2)) ≤
        1 / ((2 ^ m : ℕ) : ℝ) :=
  probability_of_exponent (total_exponent hr hm hZ hp)

theorem budget_ok : BudgetGoal := by
  intro ι T J X σ _ _ _ _ _ _ _ _ r k hr hk hσ hι hX hJ hT
  have hp := schemeBudget_le hr hk hσ hι hX hJ hT
  refine ⟨hp, ?_⟩
  intro m Z hm hZ
  rw [hT]
  exact budget_probability hr hm hZ hp

end Ramsey.AdaptiveCode
