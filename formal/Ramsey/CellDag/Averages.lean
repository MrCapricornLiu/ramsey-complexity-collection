module
public import Ramsey.CellDag.Tail
public import Ramsey.CellDag.Words

/-! # Finite averages under the concrete decidable equality instances -/

@[expose] public section
noncomputable section
open scoped Classical BigOperators
open Function Finset Filter
namespace Ramsey.CellDag

theorem word_uniform {I Z : Type} [Fintype Z] [Fintype I] [dZ : DecidableEq Z] [dI : DecidableEq I]
    {p : I → Z × Z} (hp : Injective p)
    (hn : ∀ i j, p j = (p i).swap → (p i).1 = (p i).2)
    (f : (I → Bool) → ℝ) :
    (𝔼 g : BitsGraph Z, f (readEdge g ∘ p)) = 𝔼 x, f x := by
  have h := word_mean hp hn f
  rw [Subsingleton.elim (fun a b : Z => Classical.propDecidable (a = b)) dZ,
      Subsingleton.elim (fun a b : I => Classical.propDecidable (a = b)) dI] at h
  exact h

theorem bit_tail {I : Type} [Fintype I] [dI : DecidableEq I]
    {S : Finset I} {f : (I → Bool) → ℝ}
    (h : Uses S f) (c : Changes f) {a δ n : ℝ} {r : ℕ} {P : (I → Bool) → Prop}
    (hS : S.card ≤ n) (hn : 0 < n) (hd : 0 ≤ δ)
    (hf : ∀ x, P x → a ≤ f x) (hE : (𝔼 x, f x) + δ ≤ a)
    (hr : 4*n*r ≤ δ^2) :
    (𝔼 x, flag (P x)) ≤ (1/2:ℝ)^r := by
  have ht := tail (P:=P) h c hS hn hd hf (r:=r)
  rw [Subsingleton.elim (fun a b : I => Classical.propDecidable (a = b)) dI] at ht
  exact ht hE hr

end Ramsey.CellDag
