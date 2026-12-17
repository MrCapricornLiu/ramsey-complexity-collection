module
public import Ramsey.NormEquation
public import Ramsey.EquationPack
public import Ramsey.CodeBounds

@[expose] public section

/-! # Exact capacity of a single equation on the Boolean cube

This characterizes a representation of one clause complement, not the
minimum degree of short semantic refutations by arbitrary methods.
-/

noncomputable section
open scoped Classical
open MvPolynomial Finset Module
namespace Ramsey

variable {σ F K : Type} [Field F] [Field K] {a : ℕ}

theorem booleanEval_mem_rm (P : MvPolynomial σ F) (hd : P.totalDegree ≤ a) :
    booleanEval P ∈ rm F a := by
  have heq : booleanEval P = ∑ e ∈ P.support, booleanEval (monomial e (P.coeff e)) := by
    ext x
    rw [Finset.sum_apply]
    unfold booleanEval
    conv_lhs => rw [P.as_sum,map_sum]
  rw [heq]
  refine Submodule.sum_mem _ fun e he => ?_
  have hs : e.support.card ≤ a := calc
    _ = ∑ _z ∈ e.support, (1:ℕ) := by simp
    _ ≤ e.sum (fun _ n => n) := sum_le_sum fun z hz =>
      Nat.one_le_iff_ne_zero.mpr (Finsupp.mem_support_iff.mp hz)
    _ ≤ _ := (le_totalDegree he).trans hd
  have hm : booleanEval (monomial e (P.coeff e)) = P.coeff e • bitMon F e.support := by
    funext x
    rw [booleanEval,eval_monomial,Pi.smul_apply,smul_eq_mul]
    congr 1
    unfold Finsupp.prod bitMon
    refine Finset.prod_congr rfl fun z hz => ?_
    have hn := Finsupp.mem_support_iff.mp hz
    cases ha : x z <;> simp [ha,hn]
  rw [hm]
  exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨e.support,hs,rfl⟩)

variable [Fintype σ]

theorem single_zero_bound (K : Type) [Field K] [Fintype K] [Algebra K F]
    [FiniteDimensional K F] (x₀ : σ → Bool) {P : MvPolynomial σ F}
    (hd : P.totalDegree ≤ a) (h : ∀ x, booleanEval P x = 0 ↔ x = x₀) :
    Fintype.card σ ≤ finrank K F * (Fintype.card K - 1) * a := by
  obtain ⟨Q,hQ,hPQ⟩ := norm_equation K P
  let R := 1 - Q^(Fintype.card K - 1)
  have hR : R.totalDegree ≤ finrank K F * (Fintype.card K - 1) * a := by
    refine (totalDegree_sub _ _).trans (max_le (by simp) ?_)
    refine (totalDegree_pow _ _).trans ?_
    rw [mul_assoc, mul_left_comm]
    exact Nat.mul_le_mul_left _ (hQ.trans (Nat.mul_le_mul_left _ hd))
  have hsing (x : σ → Bool) : booleanEval R x ≠ 0 ↔ x = x₀ := by
    rw [← h,← hPQ]
    change eval _ (1-Q^_) ≠ 0 ↔ _
    rw [map_sub,map_one,map_pow]
    change 1 - booleanEval Q x ^ _ ≠ 0 ↔ _
    by_cases hx : booleanEval Q x = 0
    · have hn : Fintype.card K - 1 ≠ 0 := by have := Fintype.one_lt_card (α:=K); omega
      simp [hx,hn]
    simp [FiniteField.pow_card_sub_one_eq_one _ hx,hx]
  have hne : booleanEval R ≠ 0 := fun hz => (hsing x₀).mpr rfl (congrFun hz x₀)
  have : Subsingleton {x // booleanEval R x ≠ 0} :=
    ⟨fun x y => Subtype.ext (((hsing _).mp x.property).trans ((hsing _).mp y.property).symm)⟩
  have hl := (rm_distance (booleanEval_mem_rm _ hR) hne).trans (Fintype.card_le_one_iff_subsingleton.mpr this)
  by_contra! hh
  exact (not_lt.mpr hl) (one_lt_pow₀ (by decide) (by omega))

theorem single_zero_iff (F K : Type) [Field F] [Field K] [Fintype K] [Algebra K F]
    [FiniteDimensional K F] [CharP K (Fintype.card K)] (x₀ : σ → Bool) :
    (∃ Q : MvPolynomial σ F, Q.totalDegree ≤ a ∧
      ∀ x, booleanEval Q x = 0 ↔ x = x₀) ↔
    Fintype.card σ ≤ finrank K F * (Fintype.card K - 1) * a := by
  constructor
  · rintro ⟨Q,hQ,h⟩
    exact single_zero_bound K x₀ hQ h
  intro hw
  let L (i : σ) : MvPolynomial σ F := if x₀ i then 1 - X i else X i
  have hd (i : σ) : (L i).totalDegree ≤ 1 := by
    unfold L
    split
    · exact (totalDegree_sub _ _).trans (by simp)
    · simp
  have hb (i : σ) (x : σ → Bool) : booleanEval (L i) x = 0 ∨ booleanEval (L i) x = 1 := by
    cases h : x₀ i <;> cases h' : x i <;> simp [booleanEval,L,h,h']
  obtain ⟨Q,hQ,he⟩ := pack_equation (K:=K) (p:=Fintype.card K)
    Fintype.one_lt_card L hd hb hw
  refine ⟨Q,hQ,fun x => (he x).trans ?_⟩
  rw [funext_iff]
  refine forall_congr' fun i => ?_
  cases h : x₀ i <;> cases h' : x i <;> simp [booleanEval,L,h,h']

theorem single_zero_iff_prime (E : Type) [Field E] {p : ℕ} [Fact p.Prime]
    [Algebra (ZMod p) E] [FiniteDimensional (ZMod p) E] (x₀ : σ → Bool) :
    (∃ Q : MvPolynomial σ E, Q.totalDegree ≤ a ∧
      ∀ x, booleanEval Q x = 0 ↔ x = x₀) ↔
    Fintype.card σ ≤ finrank (ZMod p) E * (p-1) * a := by
  have hc : CharP (ZMod p) (Fintype.card (ZMod p)) := by rw [ZMod.card]; infer_instance
  simpa only [ZMod.card] using single_zero_iff E (ZMod p) (a:=a) x₀

end Ramsey
