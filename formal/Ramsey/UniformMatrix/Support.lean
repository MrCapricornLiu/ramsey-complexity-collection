module
public import Ramsey.UniformMatrix.AllGoal

/-! # Compact tests and independent signs -/

@[expose] public section
noncomputable section
open Finset
open scoped Classical BigOperators
namespace Ramsey.UniformMatrix

variable {E : Type} {K : Set (E → ℝ)}

/-- The maximum on a nonempty compact test set. -/
def peak (K : Set (E → ℝ)) (f : (E → ℝ) → ℝ) : ℝ := sSup (f '' K)

theorem peak_le {f : (E → ℝ) → ℝ} {b : ℝ} (hne : K.Nonempty)
    (h : ∀ u ∈ K, f u ≤ b) : peak K f ≤ b :=
  csSup_le (hne.image f) (by rintro _ ⟨u, hu, rfl⟩; exact h u hu)

theorem le_peak {f : (E → ℝ) → ℝ} (hk : IsCompact K) (hf : Continuous f)
    {u} (hu : u ∈ K) : f u ≤ peak K f :=
  le_csSup (hk.image hf).bddAbove (Set.mem_image_of_mem _ hu)

theorem attain_peak {f : (E → ℝ) → ℝ} (hk : IsCompact K) (hne : K.Nonempty)
    (hf : Continuous f) : ∃ u ∈ K, f u = peak K f :=
  (hk.image hf).sSup_mem (hne.image f)

def spin (b : Bool) : ℝ := if b then 1 else -1

theorem spin_not (b : Bool) : spin (!b) = -spin b := by cases b <;> simp [spin]

theorem abs_spin (b : Bool) : |spin b| = 1 := by cases b <;> simp [spin]

variable [Fintype E]

/-- Support function of a class of tests. -/
def support (K : Set (E → ℝ)) (x : E → ℝ) : ℝ := peak K (fun u => x ⬝ᵥ u)

theorem le_support (hk : IsCompact K) {u : E → ℝ} (hu : u ∈ K) (x : E → ℝ) :
    x ⬝ᵥ u ≤ support K x :=
  le_peak hk (continuous_const.dotProduct continuous_id) hu

theorem support_le {x : E → ℝ} {t : ℝ} (hne : K.Nonempty)
    (h : ∀ u ∈ K, x ⬝ᵥ u ≤ t) : support K x ≤ t :=
  peak_le hne h

theorem support_combo (hk : IsCompact K) (hne : K.Nonempty)
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (x y : E → ℝ) :
    support K (a • x + b • y) ≤ a * support K x + b * support K y := by
  apply support_le hne
  intro u hu
  rw [add_dotProduct, smul_dotProduct, smul_dotProduct, smul_eq_mul, smul_eq_mul]
  exact add_le_add (mul_le_mul_of_nonneg_left (le_support hk hu x) ha)
    (mul_le_mul_of_nonneg_left (le_support hk hu y) hb)

/-- Expected support in a random sign direction. There is no dimension factor. -/
def complexity (K : Set (E → ℝ)) := 𝔼 w : E → Bool, support K (spin ∘ w)

def toggle (i : E) (w : E → Bool) (j : E) := if j = i then !(w j) else w j

omit [Fintype E] in
theorem toggle_involutive (i : E) : Function.Involutive (toggle i) := by
  intro w
  funext j
  by_cases h : j = i <;> simp [toggle, h]

theorem expect_toggle (i : E) (f : (E → Bool) → ℝ) :
    (𝔼 w, f (toggle i w)) = 𝔼 w, f w :=
  Fintype.expect_bijective _ (toggle_involutive i).bijective _ _ (fun _ => rfl)

end Ramsey.UniformMatrix
