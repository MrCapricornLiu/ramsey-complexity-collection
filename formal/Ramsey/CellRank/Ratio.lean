module
public import Ramsey.CellRank.Standard

/-! # Monotonicity of normalized punctured ranks -/

@[expose] public section
noncomputable section
open Function Finset Filter Module
open scoped Classical BigOperators

namespace Ramsey.CellRank
open Parity CellTree CellBasis CellDag

variable {n : ℕ} {A : Finset (Finset (Fin n))}

theorem shadow_subset_slice (ha : IsLowerSet (A : Set (Finset (Fin n)))) (i : ℕ) :
    (A.slice (i+1)).shadow ⊆ A.slice i := by
  intro U hu
  obtain ⟨S,hs,hsub,hc⟩ := mem_shadow_iff_exists_mem_card_add_one.mp hu
  obtain ⟨hs',he⟩ := Finset.mem_slice.mp hs
  exact Finset.mem_slice.mpr ⟨ha hsub hs',by omega⟩

theorem antitone_layers (ha : IsLowerSet (A : Set (Finset (Fin n)))) :
    Antitone (fun i => ((A.slice i).card : ℚ) / n.choose i) := by
  apply antitone_nat_of_succ_le
  intro i
  have h := local_lubell_yamamoto_meshalkin_inequality_div (𝕜:=ℚ)
    (Nat.succ_ne_zero i) (Finset.sized_slice (𝒜:=A))
  rw [Fintype.card_fin,Nat.succ_sub_one] at h
  exact h.trans (div_le_div_of_nonneg_right
    (Nat.cast_le.mpr (card_le_card (shadow_subset_slice ha i))) (by positivity))

theorem layer_le (ha : IsLowerSet (A : Set (Finset (Fin n)))) {i j : ℕ} (h : i ≤ j) :
    n.choose i * (A.slice j).card ≤ n.choose j * (A.slice i).card := by
  by_cases hj : j ≤ n
  · have hi' : 0 < (n.choose i : ℚ) := by exact_mod_cast Nat.choose_pos (h.trans hj)
    have hj' : 0 < (n.choose j : ℚ) := by exact_mod_cast Nat.choose_pos hj
    have hl := (div_le_div_iff₀ hj' hi').mp (antitone_layers ha h)
    rw [mul_comm,mul_comm (n.choose j)]
    exact_mod_cast hl
  · have he : A.slice j = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro S hs
      have hle : S.card ≤ n := by simpa using card_le_univ S
      exact hj ((Finset.mem_slice.mp hs).2 ▸ hle)
    simp [he]

theorem card_through (A : Finset (Finset (Fin n))) (d : ℕ) :
    (through d A).card = ∑ i ∈ range (d+1), (A.slice i).card := by
  simpa only [mem_range,Nat.lt_succ_iff,through,Finset.slice] using
    (sum_card_fiberwise_eq_card_filter A (range (d+1)) Finset.card).symm

theorem through_layer_le (ha : IsLowerSet (A : Set (Finset (Fin n))))
    {d j : ℕ} (h : d ≤ j) :
    volume n d * (A.slice j).card ≤ n.choose j * (through d A).card := by
  rw [volume,card_through,sum_mul,mul_sum]
  exact sum_le_sum fun i hi => layer_le ha ((Nat.le_of_lt_succ (mem_range.mp hi)).trans h)

theorem through_ratio (ha : IsLowerSet (A : Set (Finset (Fin n))))
    {d e : ℕ} (h : d ≤ e) :
    volume n d * (through e A).card ≤ volume n e * (through d A).card := by
  induction e, h using Nat.le_induction with
  | base => exact le_rfl
  | succ e h ih =>
    have he : volume n (e+1) = volume n e + n.choose (e+1) := by
      rw [volume,volume,sum_range_succ _ (e+1)]
    have hc : (through (e+1) A).card = (through e A).card + (A.slice (e+1)).card := by
      rw [card_through,card_through,sum_range_succ _ (e+1)]
    rw [he,hc,mul_add,add_mul]
    exact Nat.add_le_add ih (through_layer_le ha (Nat.le_succ_of_le h))

theorem ratio : RatioGoal := by
  intro n d e T h
  rw [rk_standard,rk_standard]
  exact through_ratio (standard_lower T) h

end Ramsey.CellRank
