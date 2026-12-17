module
public import Ramsey.CoreFlow.Forecast
public import Ramsey.CoreFlow.Support

/-! # The load at the time of a draw -/

@[expose] public section
noncomputable section
open scoped Classical BigOperators
open Function Finset Filter
namespace Ramsey.CoreFlow

open CoreCost UniformMatrix
open Real (exp)

variable {I V : Type}
  {W B : Table I V} {k A η D θ τ L M H : ℝ} {x z : I → V} {p b : I → V → ℝ}
  {w : (I → V) → ℝ} {S : Finset I} {π : I → ℕ} {i j l : I}

variable [Fintype V]

def stops (B : Table I V) (b : I → V → ℝ) (π : I → ℕ) (S : Finset I)
    (L : ℝ) (z : I → V) :=
  ∀ j ∈ S, b j (z j) + load (sample B z) (before π S j) j ≤ L

omit [Fintype V] in
theorem stretch (hW : Integral W B) (hf : First S π i) (hi : b i (z i) ≤ L)
    (hz : stops B (addMark B b i (z i)) π (S.erase i) L z) :
    stops B b π S L z := by
  intro j hj
  by_cases h : j = i
  · subst j
    have h0 : before π S i = ∅ := by
      simpa only [preceding,empty_union,before] using hf.empty ∅
    simpa only [h0,load,sum_empty,add_zero] using hi
  have he := mem_erase.mpr ⟨h,hj⟩
  have a := hz j he
  rw [before_first hf he,load,sum_insert (by simp [before]),← add_assoc]
  rw [addMark,hW.symm i j] at a
  exact a

theorem stretch_mix {s : Finset V} {g : V → (I → V) → ℝ} {q : V → I → V → ℝ}
    (hW : Integral W B) (hf : First S π i) (hs : Safe p b H L k S)
    (tail : ∀ y ∈ s, Flow W k A (S.erase i) (Function.update x i y) (q y) (g y))
    (stop : ∀ y ∈ s, ∀ z, g y z ≠ 0 → stops B (addMark B b i y) π (S.erase i) L z)
    (hz : mix (p i) s g z ≠ 0) : stops B b π S L z := by
  obtain ⟨h,he⟩ := step_value tail hz
  rw [he] at hz
  exact stretch hW hf (hs.stop _ hf.key _ (left_ne_zero_of_mul hz))
    (stop _ h _ (right_ne_zero_of_mul hz))

end Ramsey.CoreFlow
