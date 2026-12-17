module
public import Ramsey.Sparse.Bound
public import Ramsey.FieldLift
public import Ramsey.RobustNumbers

@[expose] public section

/-! # Pulling bounded-degree stability back to the original cube -/

noncomputable section
open MvPolynomial
namespace Ramsey.Sparse
open Blocks

set_option synthInstance.maxSize 1024
variable {σ F : Type} [Field F] {a b m t D : ℕ} {z : ℝ}
    {Γ : Finset (Term σ)} {A : Set (MvPolynomial σ F)}
    {φ : σ → MvPolynomial (Positions m × Fin b) F}
    {G : Family (Positions m) (Vert b)}

theorem stable_comap {I : Space (Positions m) (Fin b) F} (hφ : SimplePin φ)
    (hI : Absorbs I D) : Stable (I.comap (project φ)) D := by
  have hdeg (u : σ) : (φ u).totalDegree ≤ 1 := by
    rcases hφ u with h | h | ⟨w,h⟩ <;> simp [h]
  have hl {j : ℕ} {f : Func σ F} (hf : f ∈ Low σ F j) :
      project φ f ∈ layer (Positions m) (Fin b) F j := by
    obtain ⟨P,hP,rfl⟩ := hf
    exact ⟨bind₁ φ P,(totalDegree_bind₁_le φ hdeg P).trans hP,
      funext fun x => (eval_pin hφ P x).symm⟩
  intro a b f g hf hg hi hd
  exact hI (hl hf) (hl hg) hi hd

theorem restricted [Fintype σ] (hb : 512 ≤ b)
    (hg : ∀ S : Finset (Positions m), S.card ≤ b/8 → Regular (rm F (b/32)) G S)
    (hφ : SimplePin φ) (hA : ∀ p ∈ A, bind₁ φ p = 0 ∨ bind₁ φ p ∈ inputs G F)
    (ha : ∀ p ∈ A, p.totalDegree ≤ t) (ht : 1 ≤ t) (hD : 3*t < threshold b)
    (hz : 0 < z) (hsmall : z ≤ 1) (hd : z * (2 * (Fintype.card σ : ℝ)) ≤ t)
    (π : Derives A Γ 1) : Real.exp (z * t) ≤ Γ.card := by
  let I := idealSpace (rm F (b/32)) G (b/8-1)
  have hs : Stable (I.comap (project φ)) (3*t) := stable_comap hφ (ideal_absorbs (by omega : 1 ≤ b/8) hD hg)
  refine lower hs ?_ ?_ ht (by omega) hz hsmall hd π
  · exact const_not_ideal (r:=b/8-1) (G:=G) (F:=F) (t:=b/32) fun S hS => hg S (by omega)
  intro p hp
  refine ⟨?_,p,ha p hp,rfl⟩
  change project φ (booleanEval p) ∈ I
  rw [show project φ (booleanEval p) = peval (bind₁ φ p) from funext (eval_pin hφ p)]
  rcases hA p hp with h | h
  · rw [h,show peval (0 : MvPolynomial (Positions m × Fin b) F) = 0 by ext; simp [peval]]
    exact I.zero_mem
  · exact ideal_mono _ _ (by omega : 2 ≤ b/8-1) (eval_input (b/32) h)

theorem input_degrees (g : RG m) : ∀ p ∈ ramseyInputs (Positions m) F g,
    p.totalDegree ≤ 2*m+1 := by
  have h (i : Positions m) (x : Vert m) :
      (labelTest (F:=F) i x).totalDegree ≤ m := by
    rw [labelTest]
    refine (totalDegree_finsetProd _ _).trans ?_
    refine le_trans (b:=∑ _ : Fin m, (1:ℕ)) (Finset.sum_le_sum ?_) (by simp)
    intro j _
    cases x j
    · exact (totalDegree_sub _ _).trans (by simp)
    · simp
  rintro _ ⟨i,j,_,x,y,rfl⟩
  rw [ramseyInput,two_mul]
  refine (totalDegree_mul _ _).trans (Nat.add_le_add
    ((totalDegree_mul _ _).trans (Nat.add_le_add (h i x) (h j y))) ?_)
  unfold selector
  split_ifs
  · simp
  · exact (totalDegree_sub _ _).trans (by simp)
  · simp

theorem clique_degrees (g : RG m) : ∀ p ∈ cliqueInputs (Positions m) F g,
    p.totalDegree ≤ 2*m := by
  rintro _ ⟨i,j,_,x,y,_,rfl⟩
  rw [forbid,two_mul]
  refine (totalDegree_mul _ _).trans (Nat.add_le_add ?_ ?_)
  · simpa using block_degree (F:=F) i x
  · simpa using block_degree (F:=F) j y

end Ramsey.Sparse
