module
public import Ramsey.UniformMatrix.Support

/-! # A single test body for rectangles at every scale -/

@[expose] public section
noncomputable section
open Finset
open scoped Classical BigOperators
namespace Ramsey.UniformMatrix

open Real

abbrev Test (V : Type) := Bool × Finset V × Finset V

variable {V : Type}

def length (z : Test V) := z.2.1.card + z.2.2.card

def cells (z : Test V) := z.2.1 ×ˢ z.2.2

/-- For an independent sign table the variance is at most the reciprocal
of the sum of the side lengths. Empty rectangles just give zero. -/
def scale (z : Test V) : ℝ := √(((cells z).card : ℝ) * length z)

def atom (z : Test V) (p : V × V) : ℝ :=
  if p ∈ cells z then spin z.1 / scale z else 0

def tests (V : Type) : Set (V × V → ℝ) := convexHull ℝ (Set.range (atom (V := V)))

theorem atom_mem (z : Test V) : atom z ∈ tests V :=
  subset_convexHull ℝ _ (Set.mem_range_self _)

theorem zero_mem_tests (V : Type) : 0 ∈ tests V := by
  have eq : atom (true, (∅ : Finset V), (∅ : Finset V)) = 0 := by
    funext p
    simp [atom, cells]
  rw [← eq]
  exact atom_mem _

theorem convex_tests (V : Type) : Convex ℝ (tests V) := convex_convexHull _ _

variable [Fintype V]

theorem compact_tests (V : Type) [Fintype V] : IsCompact (tests V) :=
  (Set.finite_range _).isCompact_convexHull ℝ

theorem tests_support_le (x : V × V → ℝ) {r : ℝ}
    (h : ∀ z : Test V, x ⬝ᵥ atom z ≤ r) : support (tests V) x ≤ r := by
  have hl : IsLinearMap ℝ (fun u => x ⬝ᵥ u) :=
    ⟨fun u v => dotProduct_add x u v, fun a u => dotProduct_smul a x u⟩
  have hi : Set.range atom ⊆ {u | x ⬝ᵥ u ≤ r} := by
    rintro _ ⟨z, rfl⟩
    exact h z
  exact support_le ⟨0, zero_mem_tests V⟩ (fun _ hu => convexHull_min hi (convex_halfSpace_le hl r) hu)

theorem dot_atom (x : V × V → ℝ) (z : Test V) :
    x ⬝ᵥ atom z = (∑ p ∈ cells z, x p) * (spin z.1 / scale z) := by
  simp only [dotProduct, atom, mul_ite, mul_zero, sum_ite_mem, univ_inter, sum_mul]

theorem atom_sq (z : Test V) :
    (∑ p, atom z p ^ 2) = ((cells z).card : ℝ) / (((cells z).card : ℝ) * length z) := by
  have hs : (spin z.1)^2 = 1 := by rw [← sq_abs, abs_spin, one_pow]
  have h (p : V × V) : atom z p ^ 2 =
      if p ∈ cells z then (spin z.1 / scale z)^2 else 0 := by
    by_cases hp : p ∈ cells z <;> simp [atom, hp]
  simp only [h, sum_ite_mem, univ_inter, sum_const, nsmul_eq_mul, div_pow, hs, scale,
    sq_sqrt (by positivity : 0 ≤ ((cells z).card : ℝ) * length z)]
  ring

theorem sum_abs_le_of_tests (x : V × V → ℝ) {r : ℝ}
    (h : ∀ u ∈ tests V, x ⬝ᵥ u ≤ r)
    (B C : Finset V) (hB : 0 < B.card) (hC : 0 < C.card) :
    |∑ p ∈ B ×ˢ C, x p| ≤ r * √(((B.card : ℝ)*C.card) * ((B.card : ℝ)+C.card)) := by
  have hp := h _ (atom_mem (true, B, C))
  have hm := h _ (atom_mem (false, B, C))
  rw [dot_atom] at hp hm
  simp only [cells, scale, length, spin, card_product, Nat.cast_mul, Nat.cast_add,
    Bool.false_eq_true, ↓reduceIte] at hp hm
  have hpos : 0 < √(((B.card : ℝ)*C.card) * ((B.card : ℝ)+C.card)) := by positivity
  apply abs_le.mpr
  constructor
  · rw [← mul_div_assoc, mul_neg_one, div_le_iff₀ hpos] at hm
    linarith
  · rw [← mul_div_assoc, mul_one, div_le_iff₀ hpos] at hp
    exact hp

end Ramsey.UniformMatrix
