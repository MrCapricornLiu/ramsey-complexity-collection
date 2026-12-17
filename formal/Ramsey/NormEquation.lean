module
public import Ramsey.ResPC

@[expose] public section

/-! # Compressing an equation over an extension to its base field

At Boolean inputs all variables take values in the base field. A
coordinate of multiplication by a polynomial therefore has the same
degree bound as the polynomial. Taking the determinant yields a single
equation with the same zero set and degree growth at most the extension
degree. None of these statements requires that the fields be finite.
-/

noncomputable section
open scoped BigOperators Classical
open MvPolynomial
namespace Ramsey

variable {σ F K : Type} [Field F] [Field K] [Algebra K F]

private theorem linear_coordinate (L : F →ₗ[K] K) (P : MvPolynomial σ F) :
    ∃ Q : MvPolynomial σ K, Q.totalDegree ≤ P.totalDegree ∧
      ∀ x, booleanEval Q x = L (booleanEval P x) := by
  let Q := ∑ e ∈ P.support, monomial e (L (P.coeff e))
  refine ⟨Q,totalDegree_finsetSum_le fun e he =>
    (totalDegree_monomial_le e _).trans (le_totalDegree he),?_⟩
  intro x
  let f (z : σ) : K := if x z then 1 else 0
  let g (z : σ) : F := if x z then 1 else 0
  have hg : g = algebraMap K F ∘ f := by
    ext z
    cases h : x z <;> simp [f,g,h]
  change eval f Q = L (eval g P)
  conv_rhs => rw [P.as_sum,map_sum,map_sum]
  unfold Q
  rw [map_sum]
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [eval_monomial,eval_monomial,hg,Finsupp.prod,Finsupp.prod]
  simp only [Function.comp_apply, ← map_pow, ← map_prod]
  rw [mul_comm, mul_comm (P.coeff e), ← Algebra.smul_def, map_smul, smul_eq_mul]

private theorem determinant_degree {h a : ℕ} (M : Matrix (Fin h) (Fin h) (MvPolynomial σ K))
    (hd : ∀ i j, (M i j).totalDegree ≤ a) : M.det.totalDegree ≤ h * a := by
  rw [Matrix.det_apply']
  refine totalDegree_finsetSum_le fun τ _ => (totalDegree_mul _ _).trans ?_
  rw [← map_intCast (C : K →+* MvPolynomial σ K), totalDegree_C, zero_add]
  refine (totalDegree_finsetProd _ _).trans ?_
  exact (Finset.sum_le_sum (fun i _ => hd (τ i) i)).trans (by simp)

variable (K) [FiniteDimensional K F]

/-- One zero test over the base field for one over the extension. -/
theorem norm_equation (P : MvPolynomial σ F) :
    ∃ Q : MvPolynomial σ K, Q.totalDegree ≤ Module.finrank K F * P.totalDegree ∧
      ∀ x, booleanEval Q x = 0 ↔ booleanEval P x = 0 := by
  let b := Module.finBasis K F
  let L (i j : Fin (Module.finrank K F)) :=
    (Matrix.entryLinearMap K K i j).comp (Algebra.leftMulMatrix b).toLinearMap
  choose q hd he using fun i j => linear_coordinate (L i j) P
  let M := Matrix.of q
  refine ⟨M.det,determinant_degree M hd,?_⟩
  intro x
  let f := eval (fun z => if x z then (1 : K) else 0)
  have hm : f.mapMatrix M = Algebra.leftMulMatrix b (booleanEval P x) := by
    ext i j
    exact he i j x
  change f M.det = 0 ↔ _
  rw [RingHom.map_det,hm,← Algebra.norm_eq_matrix_det,Algebra.norm_eq_zero_iff]

/-- Change fields node for node. The premise explicitly compares
the sets of assignments falsifying the original inputs. -/
theorem ResPC.descend_field {a n : ℕ} {A : Set (MvPolynomial σ F)}
    {B : Set (MvPolynomial σ K)} (π : ResPC A a n)
    (hab : ∀ P ∈ A, ∃ Q ∈ B, ∀ x, booleanEval P x = 1 → booleanEval Q x = 1) :
    Nonempty (ResPC B (Module.finrank K F * a) n) := by
  choose N hd hn using fun P : MvPolynomial σ F => norm_equation K P
  let L := fun i => (π.line i).image N
  have hf (i : Fin n) (x : σ → Bool) :
      falsifies (L i) x ↔ falsifies (π.line i) x := by
    simp only [L,falsifies,Finset.forall_mem_image,ne_eq,hn]
  refine ⟨⟨L,?_,?_,?_⟩⟩
  · intro i Q hQ
    obtain ⟨P,hP,rfl⟩ := Finset.mem_image.mp hQ
    exact (hd P).trans (Nat.mul_le_mul_left _ (π.bound i P hP))
  · intro i
    rcases π.rule i with ⟨P,hP,h⟩ | ⟨j,k,hj,hk,h⟩
    · obtain ⟨Q,hQ,hPQ⟩ := hab P hP
      exact .inl ⟨Q,hQ,fun x hx => hPQ x (h x ((hf i x).mp hx))⟩
    · exact .inr ⟨j,k,hj,hk,fun x hx => (h x ((hf i x).mp hx)).imp
        (hf j x).mpr (hf k x).mpr⟩
  · obtain ⟨i,hi⟩ := π.root
    exact ⟨i,fun x => (hf i x).mpr (hi x)⟩

end Ramsey
