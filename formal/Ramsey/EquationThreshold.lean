module
public import Ramsey.SingleZero
public import Ramsey.EquationRamsey
public import Ramsey.EquationCover
public import Ramsey.ExtensionField

@[expose] public section

/-! # The short-proof regime for finite extensions

If a single equation can represent each clause complement, existence of
a proof of at most n nodes is equivalent to the existence of a cover of
the Boolean cube by at most (n+1)/2 input falsity sets. -/

noncomputable section
open scoped Classical
open MvPolynomial Module
namespace Ramsey

variable {σ E : Type} [Field E] {a n W p : ℕ} [Fact p.Prime]
  [Algebra (ZMod p) E] [FiniteDimensional (ZMod p) E]
  {A : Set (MvPolynomial σ E)}

theorem ResPC.exact_size (ha : 1 ≤ a) (hw : W ≤ finrank (ZMod p) E * (p-1) * a)
    (hA : ∀ P ∈ A, BitClause P W) :
    (∃ s ≤ n, Nonempty (ResPC A a s)) ↔
      ∃ U : Finset (MvPolynomial σ E), (↑U : Set _) ⊆ A ∧
        (∀ x, ∃ P ∈ U, booleanEval P x = 1) ∧ 2 * U.card ≤ n + 1 := by
  constructor
  · rintro ⟨s,hs,⟨π⟩⟩
    obtain ⟨U,hu,hc,ht⟩ := π.small_cover
    exact ⟨U,hu,hc,ht.trans (Nat.succ_le_succ hs)⟩
  rintro ⟨U,hu,hc,ht⟩
  obtain ⟨s,hs,π⟩ := ResPC.of_cover hu hc fun P hp => (hA P (hu hp)).encode ha hw
  exact ⟨s,by omega,π⟩

open Blocks
set_option synthInstance.maxSize 1024

/-- Take K to be the prime field in the norm construction. Both bounds
are simultaneous consequences of the original FieldBounds event. -/
theorem FieldBounds.prime_extension {m : ℕ} {G : SimpleGraph (Vert m)}
    (h : FieldBounds G) {g : RG m} (hg : simple g = G)
    (ha : 1 ≤ a) (hw : finrank (ZMod p) E * (p-1) * a ≤ m)
    (hm : 8 * constant p ≤ m)
    (π : Nonempty (ResPC (ramseyInputs (Positions m) E g) a n) ∨
       Nonempty (ResPC (cliqueInputs (Positions m) E g) a n)) :
    let w := finrank (ZMod p) E * (p-1) * a
    Real.exp (exponent m p w) ≤ 4*(n:ℝ) ∧
    ((128 * constant p)^(2*w) ≤ m →
      Real.exp ((m:ℝ) * Real.sqrt m / (4 * (constant p:ℝ))) ≤ 4*(n:ℝ)) := by
  intro w
  have he : (Fintype.card (ZMod p)-1) * (finrank (ZMod p) E * a) = w := by
    rw [ZMod.card,mul_left_comm,← mul_assoc]
  have hr := h.extension (ZMod p) hg ha (by rw [he]; exact hw)
    (by rw [ZMod.card]; exact hm) π
  rw [he,ZMod.card] at hr
  have hp := (Fact.out : p.Prime).two_le
  have hw' : 1 ≤ w := Nat.mul_pos (Nat.mul_pos (finrank_pos (R:=ZMod p) (M:=E))
    (by omega : 0 < p-1)) ha
  exact ⟨hr,fun h' => (Real.exp_le_exp.mpr (exponent_growing hw' hp h')).trans hr⟩

end Ramsey
