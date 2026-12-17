module
public import Ramsey.Palette.Scale

@[expose] public section

/-! # Rank on short blocks for bounded-degree semantic proofs -/

noncomputable section
open Function BinaryRamsey
namespace Ramsey.Palette

set_option synthInstance.maxSize 1024
variable {m a d b r s n : ℕ} {F : Type} [Field F]

variable {g : RG m} {e : Fin b ⊕ Fin a ≃ Fin m} {σ : Vert a → Vert d}

open Blocks Module
variable {j w t l : ℕ} {z : ℝ}

/-- The relevant constraint on the number of rows can be exponential
in the block length. In particular this covers blocks of logarithmic length. -/
theorem half_short {ι β : Type} [Fintype ι] [Fintype β]
    [DecidableEq ι] [DecidableEq β] {G : Family ι (β → Bool)}
    (hk : Fintype.card ι ≤ 2 ^ Fintype.card β)
    (hj : 2^64*j ≤ Fintype.card ι * Fintype.card β)
    (hg : ∀ S : Finset ι, S.card ≤ r → Regular (rm F (Fintype.card β/32)) G S) :
    (finrank F (layer ι β F j) : ℝ) / 2 ≤
    qr (layer ι β F j) (idealSpace (rm F (Fintype.card β/32)) G r) := by
  have hl : arraySpan F (Parity.goodSupports ι β j) ≤ layer ι β F j :=
    span_layer fun _ h => (Finset.mem_filter.mp (Finset.mem_filter.mp h).1).2
  refine le_trans ?_ (qr_mono _ hl)
  rw [array_qr F (S:=Parity.goodSupports ι β j) hg (fun _ h => (Finset.mem_filter.mp h).2),
    layer_dim, div_le_iff₀ (by norm_num), mul_comm]
  exact_mod_cast Parity.good_at_least_half_pow ι β hk hj

theorem Section.certified (h : Section e σ g) (hr : 3 ≤ r) :
    Certified (starts (fixBits e) (cliqueInputs (Positions m) F g))
      (idealSpace (rm F (a/32)) (board σ Finset.univ) (r-1)) (2*a) := by
  rintro L ⟨p,hp,hL⟩
  refine ⟨peval (MvPolynomial.bind₁ (fixBits e) p),?_,?_,hL⟩
  · rcases h.inputs p hp with hz | hin
    · rw [hz,show peval (0 : MvPolynomial (Free m a) F) = 0 by ext; simp [peval]]
      exact Submodule.zero_mem _
    exact ideal_mono _ _ (by omega : 2 ≤ r-1) (eval_input _ hin)
  · refine ⟨_,?_,rfl⟩
    rcases h.inputs p hp with hz | ⟨i,j,_,x,y,he,_⟩
    · simp [hz]
    rw [he,forbid,two_mul]
    refine (MvPolynomial.totalDegree_mul _ _).trans (Nat.add_le_add ?_ ?_)
    · simpa using block_degree (F:=F) i x
    · simpa using block_degree (F:=F) j y

theorem Section.sum_lower [Fintype F] (h : Section e σ g)
    (hσ : Rich σ (rm F (a/32))) (hr : 3 ≤ r) (hc : 2*r ≤ 2^d+1) (hk : 3*m ≤ 2^a)
    (hw : 1 ≤ w) (hw' : 2*a ≤ t*w) (hd : 2*(Fintype.card F*(Fintype.card F*(t*w))) < r*(a/32+1))
    (hj : 2^64*(t*w) ≤ 3*m*a) (hz : 0 < z) (hz' : z ≤ 1/4)
    (ht : 8*z*(3*(m:ℝ)*a) ≤ ↑(t*w))
    (π : SumProof F (starts (fixBits e) (cliqueInputs (Positions m) F g)) w l n) :
    Real.exp (z^w*t/2) ≤ 4*(l:ℝ) := by
  have hp : 1 ≤ Fintype.card F := Fintype.card_pos
  apply Blocks.size π (ideal_absorbs (by omega : 1 ≤ r) hd (regular_board hσ hc))
    (h.certified hr) (hw'.trans (Nat.le_mul_of_pos_left _ hp)) le_rfl hw hz hz'
  · simpa [Positions] using ht
  intro j hj'
  have aux := half_short (F:=F) (j:=j) (G := board σ Finset.univ) (r:=r-1)
    (ι := Positions m) (by simpa [Positions] using hk)
    (by simpa [Positions] using ((Nat.mul_le_mul_left (2^64) hj').trans hj))
  rw [Fintype.card_fin] at aux
  exact aux (fun S hs => regular_board hσ hc S (by omega))

end Ramsey.Palette
