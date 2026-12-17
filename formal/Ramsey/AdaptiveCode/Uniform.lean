module
public import Ramsey.AdaptiveCode.UniformRows
public import Ramsey.AdaptiveCode.Room
public import Ramsey.AdaptiveCode.Budget

/-! # One random graph serving all disjoint lists and all row spaces

For a fixed labeling, uniformity over fields and row spaces comes from the
common symbolic parameter table. Only the finite set of labelings enters
the outer union bound. Disjoint lists guarantee an injective labeling.
-/
@[expose] public section
noncomputable section
open scoped BigOperators
namespace Ramsey.AdaptiveCode

variable {V J X : Type} [Fintype V] [Fintype J] [DecidableEq J]
    [Fintype X] [DecidableEq X] {m k r B : ℕ}

private def missCost (k B w : ℕ) (J X : Type) [Fintype J] [DecidableEq J]
    [Fintype X] [DecidableEq X] :=
  2 * (2 : ℝ) ^ schemeBudget (Fin k) (Fin B × Fin B) J X (RowParameter k B w J) *
    (1/2 : ℝ) ^ (Fintype.card (Fin B × Fin B) / 2)

/-- All choices of field, scalar values and row spaces for one labeling. -/
private theorem missed_bound [LinearOrder V] (h : Room m k r)
    (hX : Fintype.card X = 2 ^ (256 * r)) (hJ : Fintype.card J = 2 * 2 ^ (256 * r))
    (a : RowLabel k B J ↪ V) :
    (𝔼 g : V × V → Bool, flag (Missed (Unary.rand (· = true) g) a X (2 ^ r) (32 * r))) ≤
      missCost k B (2 ^ r) J X := by
  obtain ⟨_, _, _, hfit, hdpos, hdsize, hdim, hlpos, herr⟩ := h.scheme_fit
  have hi : Fintype.card (StackedRow k (2 ^ r)) = k * 2 ^ r + 1 := by
    unfold StackedRow
    rw [Fintype.card_option, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
  have hn : 1 ≤ (2 ^ (256 * r) : ℕ) ^ k := Nat.pow_pos (Nat.two_pow_pos _)
  have cap : Fintype.card (Fin k → X) = (2 ^ (256 * r)) ^ k := by
    rw [Fintype.card_fun, Fintype.card_fin, hX]
  rw (occs := .pos [1]) [← Fintype.card_fin k] at herr
  exact scheme_rand (X := X) (affineChunks_packing a) (stack k (2 ^ r) J)
    (stack_entry k (2 ^ r) J) (by rw [hX, hJ]) (by rw [hi, hX]; exact hfit)
    hdpos (by rw [hX]; exact hdsize) (by exact_mod_cast hlpos)
    (by rw [hi]; exact Nat.cast_le.mpr hdim) (by exact_mod_cast hn)
    (by rw [cap]) herr

/-- Charge one event per injection, bounded by the number of arbitrary
labelings. The scalar parameters have already been counted in missCost. -/
private theorem all_labels_cost (h : Room m k r) (hm : m ≤ 2 ^ r)
    (hV : Fintype.card V = 2 ^ m) (hB : B = 2 ^ (704 * r))
    (hX : Fintype.card X = 2 ^ (256 * r)) (hJ : Fintype.card J = 2 * 2 ^ (256 * r)) :
    (Fintype.card (RowLabel k B J ↪ V) : ℝ) * missCost k B (2 ^ r) J X ≤
      1 / ((2 ^ m : ℕ) : ℝ) := by
  obtain ⟨_, hz, hσ, _⟩ := h.scheme_fit
  have hlabels : Fintype.card (RowLabel k B J) = k * width k r := by
    simp only [RowLabel, Fintype.card_prod, Fintype.card_fin, hB, hJ, width]
  have hparam : Fintype.card (RowParameter k B (2 ^ r) J) ≤ 2 ^ (1026 * r) := by
    unfold RowParameter
    rw [Fintype.card_prod, hlabels, Fintype.card_fin]
    exact hσ
  have hT : Fintype.card (Fin B × Fin B) = 2 ^ (704 * r) * 2 ^ (704 * r) := by
    rw [Fintype.card_prod, Fintype.card_fin, hB]
  have hcard : (Fintype.card (RowLabel k B J ↪ V) : ℝ) ≤
      ((2 ^ m : ℕ) : ℝ) ^ (k * width k r) := by
    rw [← Nat.cast_pow]
    apply Nat.cast_le.mpr
    rw [Fintype.card_embedding_eq, hV, hlabels]
    exact Nat.descFactorial_le_pow _ _
  refine (mul_le_mul_of_nonneg_right hcard (show 0 ≤ missCost k B (2 ^ r) J X by
    unfold missCost; positivity)).trans ?_
  exact (budget_ok h.r_ge h.k_pow hparam (Fintype.card_fin k) hX hJ hT).2 hm hz

theorem uniform : UniformGoal := by
  intro V _ _ m k r h hm hV
  let B : ℕ := 2 ^ (704 * r)
  let J := Fin (2 * 2 ^ (256 * r))
  have hX : Fintype.card (Domain r) = 2 ^ (256 * r) := Fintype.card_fin _
  have hJ : Fintype.card J = 2 * 2 ^ (256 * r) := Fintype.card_fin _
  let E (g : V × V → Bool) := ¬ Uniform (Unary.rand (· = true) g) k r
  let P (a : RowLabel k B J ↪ V) (g : V × V → Bool) :=
    Missed (Unary.rand (· = true) g) a (Domain r) (2 ^ r) (32 * r)
  have cover (g) (hg : E g) : ∃ a, P a g := by
    by_contra! hn
    apply hg
    intro S hs hd F _ W hw
    obtain ⟨p, U, hp, _, hu⟩ := good_of_unmissed hn S
      (fun i => by rw [hJ]; exact hs i) hd W hw
    exact ⟨p, U, hp, hu⟩
  rw [← rate_half, Unary.probability_rate]
  exact (flag_union_bound E P cover (missed_bound h hX hJ)).trans
    (all_labels_cost h hm hV rfl hX hJ)

end Ramsey.AdaptiveCode
