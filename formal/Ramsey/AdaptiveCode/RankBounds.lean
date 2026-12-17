module
public import Ramsey.AdaptiveCode.RankGoal

/-! # Size of the polynomial obtained by multiplying minors -/
@[expose] public section
noncomputable section
open MvPolynomial Finset
open scoped Classical BigOperators
namespace Ramsey.AdaptiveCode

variable {σ κ : Type}

/-- A signed monomial or zero with the indicated degree bound. -/
private def SingleTerm (p : MvPolynomial σ ℤ) (d : ℕ) : Prop :=
  p.totalDegree ≤ d ∧ ∃ (a : σ →₀ ℕ) (b : ℤ), b.natAbs ≤ 1 ∧ p = monomial a b

private theorem SingleTerm.mul {p q : MvPolynomial σ ℤ} {d e : ℕ}
    (hp : SingleTerm p d) (hq : SingleTerm q e) : SingleTerm (p*q) (d+e) := by
  refine ⟨(MvPolynomial.totalDegree_mul _ _).trans (Nat.add_le_add hp.1 hq.1), ?_⟩
  obtain ⟨a, z, hz, he⟩ := hp.2
  obtain ⟨b, w, hw, he'⟩ := hq.2
  refine ⟨a+b, z*w, ?_, by rw [he, he', monomial_mul_monomial]⟩
  rw [Int.natAbs_mul]
  exact Nat.mul_le_mul hz hw

private theorem SingleTerm.prod {α : Type} (s : Finset α) (g : α → MvPolynomial σ ℤ)
    {d : ℕ} (hg : ∀ i, SingleTerm (g i) d) : SingleTerm (∏ i ∈ s, g i) (s.card*d) := by
  induction s using Finset.induction_on with
  | empty =>
    rw [prod_empty]
    exact ⟨by simp, 0, 1, by decide, rfl⟩
  | @insert i s hi ih =>
    rw [prod_insert hi, card_insert_of_notMem hi, Nat.succ_mul, Nat.add_comm]
    exact (hg i).mul ih

private theorem SingleTerm.coeff_bound {p : MvPolynomial σ ℤ} {d : ℕ}
    (hp : SingleTerm p d) (a : σ →₀ ℕ) : (p.coeff a).natAbs ≤ 1 := by
  obtain ⟨b, z, hz, he⟩ := hp.2
  rw [he, MvPolynomial.coeff_monomial]
  split
  · exact hz
  · decide

private theorem singleTerm_entry {p : MvPolynomial σ ℤ} (hp : RankEntry p) : SingleTerm p 1 := by
  rcases hp with rfl | rfl | ⟨i, rfl⟩
  · exact ⟨by simp, 0, 0, by decide, monomial_zero.symm⟩
  · exact ⟨by simp, 0, 1, by decide, rfl⟩
  · exact ⟨by simp, Finsupp.single i 1, 1, by decide, rfl⟩

private theorem singleTerm_sign (u : ℤˣ) :
    SingleTerm ((u : ℤ) : MvPolynomial σ ℤ) 0 := by
  have he : ((u : ℤ) : MvPolynomial σ ℤ) = C (u : ℤ) := by simp
  rw [he]
  exact ⟨(totalDegree_C _).le, 0, (u : ℤ), (Int.units_natAbs u).le, rfl⟩

/-- In the product of the Leibniz expansions each tuple of permutations contributes
at most one signed monomial. Minor sizes may differ and may be zero. -/
theorem det_prod_bounds [Fintype κ] {n : κ → ℕ} {h : ℕ}
    (A : ∀ k, Matrix (Fin (n k)) (Fin (n k)) (MvPolynomial σ ℤ))
    (hn : ∀ k, n k ≤ h) (hA : ∀ k i j, RankEntry (A k i j)) :
    (∏ k, (A k).det).totalDegree ≤ Fintype.card κ * h ∧
    ∀ a, ((∏ k, (A k).det).coeff a).natAbs ≤ h.factorial ^ Fintype.card κ := by
  let term (k : κ) (π : Equiv.Perm (Fin (n k))) : MvPolynomial σ ℤ :=
    ((Equiv.Perm.sign π : ℤ) : MvPolynomial σ ℤ) * ∏ i, A k (π i) i
  have he : (∏ k, (A k).det) =
      ∑ t : ∀ k, Equiv.Perm (Fin (n k)), ∏ k, term k (t k) := by
    simp_rw [Matrix.det_apply']
    exact Fintype.prod_sum term
  have ht (k : κ) (π : Equiv.Perm (Fin (n k))) : SingleTerm (term k π) h := by
    have hp := SingleTerm.prod univ (fun i => A k (π i) i)
      (fun i => singleTerm_entry (hA k _ _))
    have hp' := (singleTerm_sign (Equiv.Perm.sign π)).mul hp
    rw [Finset.card_univ, Fintype.card_fin, Nat.mul_one, Nat.zero_add] at hp'
    exact ⟨hp'.1.trans (hn k), hp'.2⟩
  have hu (t : ∀ k, Equiv.Perm (Fin (n k))) :
      SingleTerm (∏ k, term k (t k)) (Fintype.card κ * h) := by
    simpa only [Finset.card_univ] using
      SingleTerm.prod univ (fun k => term k (t k)) (fun k => ht k _)
  rw [he]
  constructor
  · exact totalDegree_finsetSum_le fun t _ => (hu t).1
  · intro a
    rw [MvPolynomial.coeff_sum]
    calc
      _ ≤ ∑ _t : ∀ k, Equiv.Perm (Fin (n k)), 1 :=
        (Int.natAbs_sum_le _ _).trans (sum_le_sum fun t _ => (hu t).coeff_bound a)
      _ = ∏ k, (n k).factorial := by simp [Fintype.card_pi, Fintype.card_perm]
      _ ≤ h.factorial ^ Fintype.card κ := by
        simpa only [Finset.card_univ] using Finset.prod_le_pow_card univ
          (fun k => (n k).factorial) h.factorial (fun k _ => Nat.factorial_le (hn k))

end Ramsey.AdaptiveCode
