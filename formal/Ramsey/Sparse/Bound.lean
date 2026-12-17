module
public import Ramsey.Sparse.State
public import Ramsey.Sparse.Pin
public import Ramsey.Sparse.Prune

@[expose] public section

/-! # A size bound from stability under bounded-degree multiplication

A single restriction lowers the degree of every function in a small
subcube span. Only the operands at multiplication nodes have to lie in
the span. Linear combinations, including the output, need no sparsity
assumption.
-/

noncomputable section
open scoped Classical
open MvPolynomial
namespace Ramsey.Sparse

variable {σ F : Type} [Field F] {J : Submodule F (Func σ F)} {D b t L : ℕ}
    {Γ : Finset (Term σ)} {A : Set (MvPolynomial σ F)} {z : ℝ}

private theorem simulate (hJ : Stable J D) (hb : 1 ≤ b) (hD : t+b+b ≤ D)
    (hA : ∀ p ∈ A, booleanEval p ∈ J ∧ booleanEval p ∈ Low σ F b)
    {S : Finset σ} {x : Point σ} {M : Func σ F} (hM : M ∈ Low σ F t)
    (hh : ∀ i ∈ S, M * (bit F i - value F (x i)) ∈ J)
    (hs : ∀ T ∈ Γ, alive S x T → (free S T).card ≤ b)
    {f : Func σ F} (h : Derives A Γ f) : M * pin S x f ∈ J := by
  induction h with
  | @input p hp =>
    obtain ⟨hi,hl⟩ := hA p hp
    have h₁ : M * booleanEval p ∈ J := by
      rw [mul_comm]
      exact hJ hl hM hi (by omega)
    have h₂ := pin_congr hJ hM hh hl (by omega)
    rw [mul_sub] at h₂
    simpa using J.sub_mem h₁ h₂
  | zero =>
    rw [show pin S x (0 : Func σ F) = 0 from rfl,mul_zero]
    exact J.zero_mem
  | @add f g _ _ hf hg =>
    rw [show pin S x (f+g) = pin S x f + pin S x g from rfl,mul_add]
    exact J.add_mem hf hg
  | @smul c f _ hf =>
    rw [show pin S x (c • f) = c • pin S x f from rfl,mul_smul_comm]
    exact J.smul_mem c hf
  | @mul f g _ hf hg ih =>
    have hl : pin S x g ∈ Low σ F b := by
      rcases hg with hg|hg
      · exact low_mono hb (pin_low S x hg)
      · exact pin_space hs hg
    rw [show pin S x (f*g) = pin S x f * pin S x g from rfl,← mul_assoc]
    exact hJ (low_mul hM (pin_space hs hf)) hl ih hD

/-- Here z is the fraction of the surviving large terms removed by a
paid decision. There is no requirement on the characteristic of F. -/
theorem lower [Fintype σ] (hJ : Stable J D) (h1 : (1 : Func σ F) ∉ J)
    (hA : ∀ p ∈ A, booleanEval p ∈ J ∧ booleanEval p ∈ Low σ F b)
    (hb : 1 ≤ b) (hD : L+b+b ≤ D) (hz : 0 < z) (hsmall : z ≤ 1)
    (hd : z * (2 * (Fintype.card σ : ℝ)) ≤ b) (π : Derives A Γ 1) :
    Real.exp (z * L) ≤ Γ.card := by
  by_contra! hs
  obtain ⟨S,x,t,ht,⟨M,hM,hn,hh⟩,hl⟩ := prune (L:=L) Γ (State J) (start h1)
    (fun _ _ _ h h' => advance hJ h (by omega)) hz hsmall hd hs
  have h := simulate hJ hb (by omega) hA hM hh hl π
  rw [show pin S x (1 : Func σ F) = 1 from rfl,mul_one] at h
  exact hn h

end Ramsey.Sparse
