module
public import Ramsey.NormEquation
public import Ramsey.FieldNumbers

@[expose] public section

/-! # Bounds controlled by the degree of the field extension -/

noncomputable section
open scoped Classical
open MvPolynomial Module
namespace Ramsey

set_option synthInstance.maxSize 1024
variable {F K : Type} [Field F] [Field K] [Algebra K F]
  [FiniteDimensional K F] {m a n : ℕ}

theorem ResPC.ramsey_extension {g : RG m}
    (π : ResPC (ramseyInputs (Positions m) F g) a n) :
    Nonempty (ResPC (ramseyInputs (Positions m) K g) (finrank K F * a) n) := by
  apply π.descend_field K
  rintro _ ⟨i,j,hij,x,y,rfl⟩
  refine ⟨_,⟨i,j,hij,x,y,rfl⟩,fun u => ?_⟩
  simp only [booleanEval_ramseyInput]
  split <;> simp

theorem ResPC.clique_extension {g : RG m}
    (π : ResPC (cliqueInputs (Positions m) F g) a n) :
    Nonempty (ResPC (cliqueInputs (Positions m) K g) (finrank K F * a) n) := by
  apply π.descend_field K
  rintro _ ⟨i,j,hij,x,y,hxy,rfl⟩
  refine ⟨_,⟨i,j,hij,x,y,hxy,rfl⟩,fun u => ?_⟩
  let f := fun (i : Positions m) (b : Fin m) => u (i,b)
  change peval (forbid (F:=F) i j x y) f = 1 → peval (forbid (F:=K) i j x y) f = 1
  simp only [peval_forbid]
  split <;> simp

open Blocks

/-- The same graph event gives the stronger estimate in terms of
a subfield of order p. We may take the prime field. -/
theorem FieldBounds.extension (K : Type) [Field K] [Fintype K]
    {G : SimpleGraph (Vert m)} (h : FieldBounds G) {g : RG m} (hg : simple g = G)
    {E : Type} [Field E] [Algebra K E] [FiniteDimensional K E]
    (ha : 1 ≤ a)
    (hw : (Fintype.card K-1)*(finrank K E*a) ≤ m)
    (hm : 8 * constant (Fintype.card K) ≤ m)
    (π : Nonempty (ResPC (ramseyInputs (Positions m) E g) a n) ∨
       Nonempty (ResPC (cliqueInputs (Positions m) E g) a n)) :
    Real.exp (exponent m (Fintype.card K) ((Fintype.card K-1)*(finrank K E*a))) ≤
      4*(n:ℝ) := by
  refine h g hg K _ n (Nat.mul_pos (finrank_pos (R:=K) (M:=E)) ha) hw hm ?_
  rcases π with h | h
  · exact .inl (h.elim fun P => P.ramsey_extension)
  · exact .inr (h.elim fun P => P.clique_extension)

/-- An explicit superpolynomial range for varying extensions and degrees. -/
theorem Blocks.exponent_growing {w p : ℕ} (hw : 1 ≤ w) (hp : 2 ≤ p)
    (hm : (128 * constant p)^(2*w) ≤ m) :
    (m:ℝ) * Real.sqrt m / (4 * (constant p:ℝ)) ≤ exponent m p w := by
  let c := constant p
  have hc : 0 < c := by unfold c constant; positivity
  have hs : (w:ℝ) * (64 * (c:ℝ))^w ≤ Real.sqrt m := by
    apply Real.le_sqrt_of_sq_le
    have h : (w * (64*c)^w)^2 ≤ m := by
      refine (Nat.pow_le_pow_left (Nat.mul_le_mul_right _ Nat.lt_two_pow_self.le) 2).trans ?_
      rw [← mul_pow,← pow_mul,← Nat.mul_assoc, Nat.mul_comm w 2]
      exact hm
    exact_mod_cast h
  change (m:ℝ) * Real.sqrt m / (4 * (c:ℝ)) ≤ (1/(64*(c:ℝ)))^w * (m:ℝ)^2 / (4*c*w)
  rw [one_div,inv_pow,inv_mul_eq_div,div_div,div_le_div_iff₀] <;> try positivity
  calc
    _ = ((m:ℝ)*Real.sqrt m) * (w * (64*(c:ℝ))^w) * (4*c) := by ring
    _ ≤ ((m:ℝ)*Real.sqrt m) * Real.sqrt m * (4*c) := by gcongr
    _ = (m:ℝ)^2 * (4*c) := by
      rw [mul_assoc (m:ℝ), ← sq, Real.sq_sqrt (by positivity), ← sq]

end Ramsey
