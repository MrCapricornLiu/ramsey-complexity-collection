module
public import Ramsey.AdaptiveCode.CompressionGoal

/-! # Integer subset sums for patterns over varying fields -/
@[expose] public section
noncomputable section
open MvPolynomial Finset
open scoped Classical BigOperators symmDiff
namespace Ramsey.AdaptiveCode

variable {σ : Type} {p d B : ℕ} {f : Fin p → MvPolynomial σ ℤ}

/-- The first disagreement survives in its own field, including in characteristic two. -/
theorem Separates.injective_sum (h : Separates f) :
    Function.Injective (fun s : Finset (Fin p) => ∑ i ∈ s, f i) := by
  intro s t hst
  by_contra hne
  have hdiff := Finset.symmDiff_nonempty.mpr hne
  let i := (s ∆ t).min' hdiff
  have hi : i ∈ s ∆ t := Finset.min'_mem _ hdiff
  obtain ⟨F, hF, x, hn, hz⟩ := h i
  let φ := eval₂Hom (Int.castRingHom F) x
  let g := fun j => φ (f j)
  have hsum : ∑ j, ((if j ∈ s then g j else 0) - (if j ∈ t then g j else 0)) = 0 := by
    rw [Finset.sum_sub_distrib, Finset.sum_ite_mem_eq, Finset.sum_ite_mem_eq, sub_eq_zero]
    exact (map_sum φ f s).symm.trans ((congrArg φ hst).trans (map_sum φ f t))
  rw [Finset.sum_eq_single_of_mem i (Finset.mem_univ i)] at hsum
  · have hgi : g i ≠ 0 := hn
    rcases Finset.mem_symmDiff.mp hi with ⟨hs, ht⟩ | ⟨ht, hs⟩ <;>
      simp [hs, ht, hgi] at hsum
  · intro j _ hji
    by_cases hj : j ∈ s ∆ t
    · have hgj : g j = 0 := hz j (lt_of_le_of_ne (Finset.min'_le _ _ hj) hji.symm)
      simp [hgj]
    · rw [Finset.mem_symmDiff] at hj
      have hj' : j ∈ s ↔ j ∈ t := by tauto
      simp [hj']

private theorem sum_coeff_bound (hc : ∀ i a, ((f i).coeff a).natAbs ≤ B)
    (s : Finset (Fin p)) (a : σ →₀ ℕ) :
    ((∑ i ∈ s, f i).coeff a).natAbs ≤ p * B := by
  rw [MvPolynomial.coeff_sum]
  calc
    _ ≤ ∑ i ∈ s, ((f i).coeff a).natAbs := Int.natAbs_sum_le _ _
    _ ≤ ∑ _i ∈ s, B := Finset.sum_le_sum fun i _ => hc i a
    _ = s.card * B := by rw [Finset.sum_const, smul_eq_mul]
    _ ≤ p * B := Nat.mul_le_mul_right _ (card_finset_fin_le s)

private theorem sum_coeff_zero (hd : ∀ i, (f i).totalDegree ≤ d) (s : Finset (Fin p))
    (a : σ →₀ ℕ) (ha : ¬ ∀ j, a j ≤ d) : (∑ i ∈ s, f i).coeff a = 0 := by
  rw [MvPolynomial.coeff_sum]
  refine Finset.sum_eq_zero fun i _ => ?_
  by_contra hne
  apply ha
  intro j
  exact (monomial_le_degreeOf j (mem_support_iff.mpr hne)).trans
    ((degreeOf_le_totalDegree _ j).trans (hd i))

private def shiftCoeff {M : ℕ} (z : ℤ) (hz : z.natAbs ≤ M) : Fin (2*M+1) :=
  ⟨(z + (M : ℤ)).toNat, by omega⟩

private theorem shiftCoeff_inj {M : ℕ} {z w : ℤ} {hz : z.natAbs ≤ M} {hw : w.natAbs ≤ M}
    (h : shiftCoeff z hz = shiftCoeff w hw) : z = w := by
  have h' : (z + (M : ℤ)).toNat = (w + (M : ℤ)).toNat := congrArg Fin.val h
  omega

/-- Encode each subset sum by the coefficients in the exponent box. All coefficients
outside this box vanish, so equality of tables forces equality of the subsets. -/
theorem pattern : PatternGoal := by
  intro σ _ p d B f hs hd hc
  let exponent (u : σ → Fin (d+1)) : σ →₀ ℕ :=
    Finsupp.equivFunOnFinite.symm (fun j => (u j).val)
  let table (s : Finset (Fin p)) (u : σ → Fin (d+1)) : Fin (2*(p*B)+1) :=
    shiftCoeff _ (sum_coeff_bound hc s (exponent u))
  have hinj : Function.Injective table := by
    intro s t hst
    apply hs.injective_sum
    apply MvPolynomial.ext
    intro a
    by_cases ha : ∀ j, a j ≤ d
    · let u : σ → Fin (d+1) := fun j => ⟨a j, Nat.lt_succ_of_le (ha j)⟩
      have hu : exponent u = a := Finsupp.equivFunOnFinite_symm_coe a
      have he := shiftCoeff_inj (congrFun hst u)
      rwa [hu] at he
    · rw [sum_coeff_zero hd s a ha, sum_coeff_zero hd t a ha]
  simpa only [Fintype.card_finset, Fintype.card_fun, Fintype.card_fin, Nat.mul_assoc]
    using Fintype.card_le_of_injective table hinj

private theorem linear_le_half_pow (q : ℕ) : q + 3 ≤ 2^(q/2+2) := by
  induction q using Nat.twoStepInduction with
  | zero | one => decide
  | more n hn _ =>
    rw [show (n+2)/2 + 2 = n/2 + 2 + 1 by omega, pow_succ]
    omega

/-- Remove the dependence on the number of patterns on the right-hand side.
The argument works even for empty families and zero coefficient bounds. -/
theorem clog_of_pow_le {T r s : ℕ} (h : 2^p ≤ (2*p*B+1)^T)
    (hT : T ≤ 2^r) (hB : B ≤ 2^(2^s)) : Nat.clog 2 p ≤ 2*(2+r+s) := by
  let q := Nat.clog 2 p
  have hbase : 2*p*B+1 ≤ 2^(q + 2^s + 2) := by
    have hp : p ≤ 2^q := Nat.le_pow_clog Nat.one_lt_two _
    have hprod := Nat.mul_le_mul hp hB
    have hpos : 0 < 2^q * 2^(2^s) := by positivity
    rw [Nat.mul_assoc, pow_add, pow_add]
    omega
  have hp : p ≤ (q + 2^s + 2)*T := by
    apply (Nat.pow_le_pow_iff_right Nat.one_lt_two).mp
    rw [pow_mul]
    exact h.trans (Nat.pow_le_pow_left hbase T)
  have hlin : q + 2^s + 2 ≤ (q+3)*2^s := by
    rw [Nat.succ_mul (q+2)]
    have := Nat.le_mul_of_pos_right (q+2) (Nat.two_pow_pos s)
    omega
  have hq : q ≤ q/2 + 2 + s + r := by
    apply Nat.clog_le_of_le_pow
    rw [pow_add, pow_add]
    exact hp.trans (Nat.mul_le_mul (hlin.trans
      (Nat.mul_le_mul_right _ (linear_le_half_pow q))) hT)
  change q ≤ _
  omega

/-- A base-two bound in terms of the degree, number of variables and coefficient
bound alone. In particular the coefficient bound enters through two logarithms. -/
theorem pattern_clog [Fintype σ] (hs : Separates f) (hd : ∀ i, (f i).totalDegree ≤ d)
    (hc : ∀ i a, ((f i).coeff a).natAbs ≤ B) :
    Nat.clog 2 p ≤ 2*(2 + Fintype.card σ * Nat.clog 2 (d+1) + Nat.clog 2 (Nat.clog 2 B)) := by
  refine clog_of_pow_le (pattern σ p d B f hs hd hc) ?_ ?_
  · rw [Nat.mul_comm, pow_mul]
    exact Nat.pow_le_pow_left (Nat.le_pow_clog Nat.one_lt_two _) _
  · exact (Nat.le_pow_clog Nat.one_lt_two B).trans
      (Nat.pow_le_pow_right (by decide) (Nat.le_pow_clog Nat.one_lt_two _))

end Ramsey.AdaptiveCode
