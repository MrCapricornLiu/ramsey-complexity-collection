module
public import Ramsey.UniformMatrix.Minimax
public import Ramsey.UniformMatrix.Contraction

/-! # A single random graph controls both orientations of every masking problem -/

@[expose] public section
noncomputable section
open Finset
open scoped Classical BigOperators
namespace Ramsey.UniformMatrix

variable {V : Type}

def bad (g : BitsGraph V) (c : Bool) (p : V × V) : Prop :=
  p.1 ≠ p.2 ∧ edge g p.1 p.2 ≠ c

def good (g : BitsGraph V) (c : Bool) (p : V × V) : Prop :=
  p.1 ≠ p.2 ∧ edge g p.1 p.2 = c

/-- Read edge bits on a chosen orientation, leaving the unused input bits untouched. -/
private def extract (D : V × V → Prop) (g : BitsGraph V) (p : V × V) : Bool :=
  if D p then edge g p.1 p.2 else g p.1 p.2

private theorem extract_bijective {D : V × V → Prop}
    (hd : ∀ p, D p → ¬ D p.swap) : Function.Bijective (extract D) := by
  let f := fun (g : BitsGraph V) (x y : V) => extract D g (x,y)
  have hf : Function.Involutive f := by
    intro g
    funext x y
    by_cases h : D (x,y)
    · have h' : ¬ D (y,x) := hd _ h
      simp [f, extract, edge, h, h']
    · simp [f, extract, h]
  exact (Equiv.curry V V Bool).symm.bijective.comp hf.bijective

private def cutPositive (D : V × V → Prop) (c : Bool) (p : V × V) (t : ℝ) : ℝ :=
  if D p then -spin c * max t 0 else 0

private theorem cut_cont (D : V × V → Prop) (c : Bool) (p : V × V) :
    Continuous (cutPositive D c p) := by
  unfold cutPositive
  by_cases h : D p
  · simp only [ite_eq_left h]
    fun_prop
  · simp only [ite_eq_right h]
    exact continuous_const

variable [Fintype V] {K : Set (V × V → ℝ)}

private theorem directed (hk : IsCompact K) (hne : K.Nonempty) (c : Bool)
    (D : V × V → Prop) (hd : ∀ p, D p → ¬ D p.swap) :
    (𝔼 g : BitsGraph V, peak K (probe (cutPositive D c) (extract D g))) ≤ complexity K := by
  let : DecidableEq (V × V) := Classical.decEq _
  rw [Fintype.expect_bijective _ (extract_bijective hd) _
    (fun w => peak K (probe (cutPositive D c) w)) (fun _ => rfl)]
  refine contract hk hne (cutPositive D c) (cut_cont D c) ?_
  intro p x y
  by_cases h : D p
  · simp only [cutPositive, ite_eq_left h, ← mul_sub, abs_mul, abs_neg, abs_spin, one_mul]
    exact abs_max_sub_max_le_abs x y 0
  · simp [cutPositive, h, abs_nonneg]

private theorem cut_continuous (D : V × V → Prop) (c : Bool) (g : BitsGraph V) :
    Continuous (probe (cutPositive D c) (extract D g)) :=
  probe_continuous (cut_cont D c) _

omit [Fintype V] in
private theorem coeff (c : Bool) (g : BitsGraph V) (p : V × V) (h : p.1 ≠ p.2) (t : ℝ) :
    (flag (bad g c p) - flag (good g c p)) * max t 0 =
      spin (edge g p.1 p.2) * (-spin c * max t 0) := by
  cases c <;> cases he : edge g p.1 p.2 <;> simp [bad, good, h, he, spin, flag]

/-- No independence is assumed between reverse entries of a rectangle.
Each of the two strict triangles is controlled by contraction separately. -/
theorem expected_certificate (hk : IsCompact K) (hne : K.Nonempty) (c : Bool) :
    (𝔼 g : BitsGraph V, certificate K (bad g c) (good g c)) ≤ 2 * complexity K := by
  let e := Fintype.equivFin V
  let D := fun p : V × V => e p.1 < e p.2
  let D' := fun p : V × V => e p.2 < e p.1
  have hd : ∀ p, D p → ¬ D p.swap := fun _ h => not_lt.mpr (le_of_lt h)
  have hd' : ∀ p, D' p → ¬ D' p.swap := fun _ h => not_lt.mpr (le_of_lt h)
  let cost := fun (D : V × V → Prop) (g : BitsGraph V) =>
    peak K (probe (cutPositive D c) (extract D g))
  calc
    _ ≤ 𝔼 g, (cost D g + cost D' g) := by
      apply expect_le_expect
      intro g _
      apply peak_le hne
      intro u hu
      refine le_trans ?_ (add_le_add (le_peak hk (cut_continuous D c g) hu)
        (le_peak hk (cut_continuous D' c g) hu))
      unfold probe
      rw [← sum_add_distrib]
      apply sum_le_sum
      intro p _
      rcases lt_trichotomy (e p.1) (e p.2) with h | h | h
      · rw [coeff c g p (e.injective.ne_iff.mp h.ne)]
        simp [D, D', cutPositive, extract, h, h.not_gt]
      · simp [bad, good, flag, D, D', cutPositive, e.injective h]
      · rw [coeff c g p (e.injective.ne_iff.mp h.ne')]
        simp [D, D', cutPositive, extract, h, h.not_gt]
    _ ≤ _ := by
      rw [expect_add_distrib, two_mul]
      exact add_le_add (directed hk hne c D hd) (directed hk hne c D' hd')

end Ramsey.UniformMatrix
