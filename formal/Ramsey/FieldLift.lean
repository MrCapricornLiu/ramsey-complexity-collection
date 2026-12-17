module
public import Ramsey.ResPC
public import Ramsey.BranchPC

@[expose] public section

/-! # Restriction and the semantic finite-field lower bound -/

noncomputable section
open MvPolynomial
namespace Ramsey.Blocks

set_option synthInstance.maxSize 1024
variable {σ ι β F : Type} [Field F]
  {a b m n d t w q : ℕ} {z : ℝ}

theorem block_degree [Fintype β] (i : ι) (x : β → Bool) :
    (blockIndicator (F:=F) i x).totalDegree ≤ Fintype.card β := by
  rw [blockIndicator]
  refine (totalDegree_finsetProd _ _).trans ?_
  refine le_trans (b:=∑ _ : β, (1:ℕ)) (Finset.sum_le_sum ?_) (by simp)
  intro j _
  cases x j
  · exact (totalDegree_sub _ _).trans (by simp)
  · simp

theorem certified {A : Set (MvPolynomial σ F)}
    {φ : σ → MvPolynomial (Positions m × Fin b) F}
    {G : Family (Positions m) (Vert b)} (hb : 512 ≤ b)
    (hA : ∀ p ∈ A, bind₁ φ p = 0 ∨ bind₁ φ p ∈ inputs G F) :
    Certified (starts φ A) (idealSpace (rm F (b/32)) G (b/8-1)) (2*b) := by
  rintro L ⟨p,hp,hL⟩
  refine ⟨peval (bind₁ φ p),?_,?_,hL⟩
  · rcases hA p hp with h | h
    · rw [h,show peval (0 : MvPolynomial (Positions m × Fin b) F) = 0 by ext; simp [peval]]
      exact Submodule.zero_mem _
    · exact ideal_mono _ _ (by omega : 2 ≤ b/8-1) (eval_input (b/32) h)
  · refine ⟨_,?_,rfl⟩
    rcases hA p hp with h | ⟨i,j,_,x,y,h,_⟩
    · simp [h]
    rw [h,forbid,two_mul]
    refine (totalDegree_mul _ _).trans (Nat.add_le_add ?_ ?_)
    · simpa using block_degree (F:=F) i x
    · simpa using block_degree (F:=F) j y

/-- Finite numerical hypotheses for the approximation bound. -/
structure Scale (m b q w t : ℕ) (z : ℝ) : Prop where
  pos : 1 ≤ w
  leaf : 2*b ≤ q*(t*w)
  degree : 2*(q*(q*(t*w))) < threshold b
  count : 2^64*(t*w) ≤ 3*m*b
  low : 0 < z
  high : z ≤ 1/4
  tail : 8*z*(3*(m:ℝ)*b) ≤ ↑(t*w)

variable [Fintype F]

theorem restricted_size {A : Set (MvPolynomial σ F)}
    {φ : σ → MvPolynomial (Positions m × Fin b) F}
    {G : Family (Positions m) (Vert b)}
    (hb : 512 ≤ b) (hk : 3*m ≤ b^2)
    (hg : ∀ S : Finset (Positions m), S.card ≤ b/8 → Regular (rm F (b/32)) G S)
    (hφ : SimplePin φ) (hA : ∀ p ∈ A, bind₁ φ p = 0 ∨ bind₁ φ p ∈ inputs G F)
    (π : ResPC A d n) (hw : w = (Fintype.card F-1)*d)
    (h : Scale m b (Fintype.card F) w t z) :
    Real.exp (z^w*t/2) ≤ 4*(n:ℝ) := by
  subst w
  apply size (translate hφ π) (ideal_absorbs (by omega : 1 ≤ b/8) h.degree hg)
    (certified hb hA) h.leaf le_rfl h.pos h.low h.high
  · simpa [Positions] using h.tail
  · intro j hj
    have aux := half_layer (F:=F) (j:=j) (G:=G) (r:=b/8-1) (by simpa using hb)
      (by simpa [Positions] using hk)
      (by simpa [Positions] using ((Nat.mul_le_mul_left (2^64) hj).trans h.count))
    rw [Fintype.card_fin] at aux
    exact aux (fun S hs => hg S (by omega))

end Ramsey.Blocks

namespace Ramsey
open Blocks

variable {a b m n d t w : ℕ} {z : ℝ} {e : Fin a ⊕ Fin b ≃ Fin m} {g : RG m}
  {F : Type} [Field F] [Fintype F]

/-- The same prefix test works for both input sets, with the selector
pinned to the clique branch if present. -/
theorem Witnesses.field_size (h : Witnesses e g) (hb : 512 ≤ b) (hk : 3*m ≤ b^2)
    (hw : w = (Fintype.card F-1)*d) (hs : Scale m b (Fintype.card F) w t z)
    (π : Nonempty (ResPC (ramseyInputs (Positions m) F g) d n) ∨
      Nonempty (ResPC (cliqueInputs (Positions m) F g) d n)) :
    Real.exp (z^w*t/2) ≤ 4*(n:ℝ) := by
  obtain ⟨p,hp,hg⟩ := h F
  rcases π with hπ | hπ
  · exact restricted_size hb hk hg (pin_leaf e p) (pin_input e p hp g) (Classical.choice hπ) hw hs
  · exact restricted_size hb hk hg (fun v => pin_leaf e p (some v))
      (pin_clique_input e p hp g) (Classical.choice hπ) hw hs

end Ramsey
