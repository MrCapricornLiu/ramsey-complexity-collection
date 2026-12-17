module
public import Ramsey.AdaptiveCode.Pattern

/-! # Counting the actual monomials by total degree -/
@[expose] public section
noncomputable section
open MvPolynomial Finset
open scoped Classical BigOperators
namespace Ramsey.AdaptiveCode

variable {σ : Type} {p d B : ℕ} {f : Fin p → MvPolynomial σ ℤ}

/-- A set of exponents of total degree at most d embeds into the degree-d multisets
on one more variable, the extra multiplicity being the unused degree. -/
theorem card_exponents_le_choose [Fintype σ] (A : Finset (σ →₀ ℕ))
    (hd : ∀ a ∈ A, (a.sum fun _ k => k) ≤ d) :
    A.card ≤ (Fintype.card σ + d).choose (Fintype.card σ) := by
  let e := Sym.equivNatSumOfFintype (Option σ) d
  let pad (a : A) : Option σ → ℕ := fun o => o.elim (d - ∑ j, a.val j) a.val
  have hpad (a : A) : ∑ o, pad a o = d := by
    have h := hd a.val a.property
    rw [Finsupp.sum_fintype _ _ (by simp)] at h
    rw [Fintype.sum_option]
    exact Nat.sub_add_cancel h
  let g (a : A) := e.symm ⟨pad a, hpad a⟩
  have hinj : Function.Injective g := by
    intro a b h
    apply Subtype.ext
    apply Finsupp.ext
    intro j
    exact congrArg (fun u => u.val (some j)) (e.symm.injective h)
  have h := Fintype.card_le_of_injective g hinj
  rw [Fintype.card_coe, Sym.card_sym_eq_choose, Fintype.card_option,
    show Fintype.card σ + 1 + d - 1 = Fintype.card σ + d by omega] at h
  exact h.trans_eq (Nat.choose_symm_of_eq_add (Nat.add_comm _ _))

/-- Count the integer values possible at each exponent separately. Starting each
coordinate at the sum of the negative terms leaves an interval of length at most
the sum of the absolute values, regardless of which signs occur. -/
theorem pattern_coeff_product (A : Finset (σ →₀ ℕ)) (hs : Separates f)
    (ha : ∀ i, (f i).support ⊆ A) :
    2^p ≤ ∏ a ∈ A, ((∑ i, ((f i).coeff a).natAbs) + 1) := by
  let width (a : σ →₀ ℕ) := ∑ i, ((f i).coeff a).natAbs
  let lo (a : σ →₀ ℕ) := ∑ i, min ((f i).coeff a) 0
  have hbound (s : Finset (Fin p)) (a : σ →₀ ℕ) :
      0 ≤ (∑ i ∈ s, f i).coeff a - lo a ∧
      (∑ i ∈ s, f i).coeff a - lo a ≤ (width a : ℤ) := by
    unfold lo width
    rw [MvPolynomial.coeff_sum, ← Finset.sum_ite_mem_eq s, ← Finset.sum_sub_distrib, Nat.cast_sum]
    constructor
    · exact Finset.sum_nonneg fun i _ => by split <;> omega
    · exact Finset.sum_le_sum fun i _ => by split <;> omega
  let tab (s : Finset (Fin p)) (a : A) : Fin (width a.val + 1) :=
    ⟨((∑ i ∈ s, f i).coeff a.val - lo a.val).toNat, by have := hbound s a.val; omega⟩
  have hinj : Function.Injective tab := by
    intro s t hst
    apply hs.injective_sum
    apply MvPolynomial.ext
    intro a
    by_cases h : a ∈ A
    · have he : ((∑ i ∈ s, f i).coeff a - lo a).toNat =
          ((∑ i ∈ t, f i).coeff a - lo a).toNat :=
        congrArg Fin.val (congrFun hst ⟨a,h⟩)
      have he' := congrArg (fun n : ℕ => (n : ℤ)) he
      rw [Int.toNat_of_nonneg (hbound s a).1, Int.toNat_of_nonneg (hbound t a).1] at he'
      exact sub_left_inj.mp he'
    · have hzero (i) : (f i).coeff a = 0 :=
        Classical.byContradiction fun hne => h (ha i (MvPolynomial.mem_support_iff.mpr hne))
      rw [MvPolynomial.coeff_sum, MvPolynomial.coeff_sum]
      simp only [hzero, Finset.sum_const_zero]
  rw [← Finset.prod_coe_sort]
  simpa only [Fintype.card_finset, Fintype.card_pi, Fintype.card_fin, width]
    using Fintype.card_le_of_injective tab hinj

/-- A common support set suffices irrespective of the ambient number of variables. -/
theorem pattern_support (A : Finset (σ →₀ ℕ)) (hs : Separates f)
    (ha : ∀ i, (f i).support ⊆ A) (hc : ∀ i a, ((f i).coeff a).natAbs ≤ B) :
    2^p ≤ (p*B+1)^A.card := by
  apply (pattern_coeff_product A hs ha).trans
  apply Finset.prod_le_pow_card
  intro a _
  apply Nat.add_le_add_right
  calc
    _ ≤ ∑ _i : Fin p, B := Finset.sum_le_sum fun i _ => hc i a
    _ = p * B := by simp

/-- For sparse families count only the monomials that actually occur. -/
theorem pattern_support_union (hs : Separates f) (hc : ∀ i a, ((f i).coeff a).natAbs ≤ B) :
    2^p ≤ (p*B+1)^(Finset.univ.biUnion fun i => (f i).support).card :=
  pattern_support _ hs (fun i _ h => mem_biUnion.mpr ⟨i, mem_univ _, h⟩) hc

/-- The total-degree version with stars and bars in the exponent. -/
theorem pattern_choose_sharp [Fintype σ] (hs : Separates f) (hd : ∀ i, (f i).totalDegree ≤ d)
    (hc : ∀ i a, ((f i).coeff a).natAbs ≤ B) :
    2^p ≤ (p*B+1)^((Fintype.card σ + d).choose (Fintype.card σ)) := by
  apply (pattern_support_union hs hc).trans
  refine Nat.pow_le_pow_right (by positivity) (card_exponents_le_choose _ ?_)
  intro a ha'
  obtain ⟨i, _, hi⟩ := mem_biUnion.mp ha'
  exact (MvPolynomial.le_totalDegree hi).trans (hd i)

/-- The total-degree bound in the same normalization as PatternGoal. -/
theorem pattern_choose [Fintype σ] (hs : Separates f) (hd : ∀ i, (f i).totalDegree ≤ d)
    (hc : ∀ i a, ((f i).coeff a).natAbs ≤ B) :
    2^p ≤ (2*p*B+1)^((Fintype.card σ + d).choose (Fintype.card σ)) := by
  apply (pattern_choose_sharp hs hd hc).trans
  exact Nat.pow_le_pow_left (by rw [Nat.mul_assoc]; omega) _

/-- The sharper logarithmic bound using the full total-degree restriction. -/
theorem pattern_choose_clog [Fintype σ] (hs : Separates f) (hd : ∀ i, (f i).totalDegree ≤ d)
    (hc : ∀ i a, ((f i).coeff a).natAbs ≤ B) :
    Nat.clog 2 p ≤ 2*(2 + Nat.clog 2 ((Fintype.card σ + d).choose (Fintype.card σ)) +
      Nat.clog 2 (Nat.clog 2 B)) := by
  apply clog_of_pow_le (pattern_choose hs hd hc) (Nat.le_pow_clog Nat.one_lt_two _)
  exact (Nat.le_pow_clog Nat.one_lt_two B).trans
    (Nat.pow_le_pow_right (by decide) (Nat.le_pow_clog Nat.one_lt_two _))

end Ramsey.AdaptiveCode
