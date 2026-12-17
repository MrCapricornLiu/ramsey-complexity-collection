module
public import Ramsey.Guards.Algebra
public import Ramsey.Guards.Average

/-! # Exact counts for one insertion and one rank-preserving step -/

@[expose] public section
noncomputable section
open Finset Filter Function Module Submodule
open scoped Classical BigOperators
namespace Ramsey.Guards

section
variable {h q : ℕ}

theorem sum_cells (f : Addr h → Addr h → Addr q → ℝ) :
    (∑ p : Cell h q, f p.u p.w p.z) =
      ∑ u, ∑ w, ∑ z, mark (dotProduct u w = 1) * f u w z := by
  let g : Addr h × Addr h × Addr q → ℝ :=
    fun a => mark (dotProduct a.1 a.2.1 = 1) * f a.1 a.2.1 a.2.2
  trans ∑ a, g a
  · refine Fintype.sum_of_injective (fun p : Cell h q => p.val)
      Subtype.val_injective _ _ ?_ ?_
    · intro a ha
      have hn : ¬ dotProduct a.1 a.2.1 = 1 := fun e => ha ⟨⟨a,e⟩,rfl⟩
      simp [g,hn]
    · intro p
      unfold g
      rw [mark_of p.property, one_mul]
      rfl
  · rw [Fintype.sum_prod_type]
    exact sum_congr rfl fun _ _ => Fintype.sum_prod_type _

theorem sum_inside (U : Plane h) (f : Addr h → ℝ) :
    (∑ x, mark (x ∈ U) * f x) = ∑ x : U, f x := by
  symm
  refine Fintype.sum_of_injective (fun p : U => p.val)
    Subtype.val_injective _ _ ?_ ?_
  · intro a ha
    have hn : a ∉ U := fun e => ha ⟨⟨a,e⟩,rfl⟩
    simp [hn]
  · intro a
    rw [mark_of a.property, one_mul]

theorem sum_plane (U : Plane h) :
    (∑ x, mark (x ∈ U)) = (2 : ℝ) ^ finrank K U := by
  simpa [plane_card] using sum_inside U (fun _ => 1)

theorem count_perp_one (U : Plane h) (u : Addr h) :
    2 * (∑ w : perp U, mark (dotProduct u w.val = 1)) =
      (1 - mark (u ∈ U)) * (2 : ℝ) ^ (h - finrank K U) := by
  by_cases hu : u ∈ U
  · have hz (w : perp U) : dotProduct u w.val = 0 := (mem_perp.mp w.property) _ hu
    simp [hu,hz]
  have hn : u ∉ perp (perp U) := by rwa [perp_perp]
  rw [mem_perp] at hn
  push Not at hn
  obtain ⟨w₀,hw,hne⟩ := hn
  have he : dotProduct u w₀ = 1 := (dotProduct_comm _ _).trans (bit_one hne)
  let f : perp U → ℝ := fun w => mark (dotProduct u w.val = 1)
  have hf : (∑ w, f w) = ∑ w, (1 - f w) := by
    refine Fintype.sum_equiv (Equiv.addRight (⟨w₀,hw⟩ : perp U)) _ _ fun w => ?_
    change mark (dotProduct u w.val = 1) = 1 - mark (dotProduct u (w.val + w₀) = 1)
    rw [dotProduct_add, he]
    by_cases h₀ : dotProduct u w.val = 0
    · simp [h₀]
    · rw [bit_one h₀, show (1:K) + 1 = 0 by decide]
      simp
  rw [sum_sub_distrib, sum_const, card_univ, plane_card, dim_perp,
    nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat, mul_one] at hf
  rw [mark_not hu, sub_zero, one_mul]
  change 2 * (∑ w, f w) = _
  linarith

end

section
variable {h q : ℕ}

/-- Count the choices in the gap between two subspaces.
The factor two avoids a division in the fiber count. -/
theorem count_window (U W : Plane h) (hU : U ≤ W) (f : Addr h → Addr q) :
    2 * (∑ p : Cell h q, mark (p.u ∈ W ∧ p.w ∈ perp U ∧ p.z = f p.u)) =
      (2 : ℝ)^h * (2^(finrank K W - finrank K U) - 1) := by
  rw [sum_cells (fun u w z => mark (u ∈ W ∧ w ∈ perp U ∧ z = f u)), mul_sum]
  have step (u : Addr h) :
      2 * (∑ w, ∑ z : Addr q,
        mark (dotProduct u w = 1) * mark (u ∈ W ∧ w ∈ perp U ∧ z = f u)) =
      (mark (u ∈ W) - mark (u ∈ U)) * (2 : ℝ)^(h - finrank K U) := by
    have hz (w : Addr h) :
        (∑ z : Addr q, mark (dotProduct u w = 1) *
          mark (u ∈ W ∧ w ∈ perp U ∧ z = f u)) =
        mark (u ∈ W) * (mark (w ∈ perp U) * mark (dotProduct u w = 1)) := by
      rw [Fintype.sum_eq_single (f u)]
      · simp only [and_true, mark_and]
        ring
      intro z hz
      simp [hz]
    simp_rw [hz]
    rw [← mul_sum, sum_inside (perp U) (fun w => mark (dotProduct u w = 1)),
      mul_left_comm, count_perp_one]
    by_cases hu : u ∈ U
    · simp [hu,hU hu]
    · simp [hu]
  simp_rw [step]
  rw [← sum_mul, sum_sub_distrib, sum_plane, sum_plane, sub_mul,
    ← pow_add, ← pow_add, mul_sub, mul_one, ← pow_add]
  have ha := dim_le U
  have hb := Submodule.finrank_mono hU
  rw [show finrank K W + (h - finrank K U) = h + (finrank K W - finrank K U) by omega,
    show finrank K U + (h - finrank K U) = h by omega]

theorem cell_card (h q : ℕ) :
    2 * (Fintype.card (Cell h q) : ℝ) = 2^h * (2^h - 1) * 2^q := by
  have he (z : Addr q) :
      2 * (∑ p : Cell h q, mark (p.z = z)) = (2:ℝ)^h * (2^h - 1) := by
    have hp : perp (⊥ : Plane h) = ⊤ := by
      ext x
      simp [mem_perp]
    simpa [hp, Addr, K] using
      count_window (⊥ : Plane h) ⊤ bot_le (fun _ => z)
  have hs (p : Cell h q) : (∑ z : Addr q, mark (p.z = z)) = 1 := by
    rw [Fintype.sum_eq_single p.z]
    · exact mark_of rfl
    · exact fun z hz => mark_not (Ne.symm hz)
  calc
    _ = 2 * (∑ p : Cell h q, ∑ z : Addr q, mark (p.z = z)) := by simp [hs]
    _ = _ := by
      rw [sum_comm, mul_sum]
      simp_rw [he]
      simp [Addr, ZMod.card, mul_comm]

theorem cells_nonempty (h q : ℕ) (hh : 0 < h) : Nonempty (Cell h q) := by
  have ht : (1:ℝ) < 2^h := one_lt_pow₀ (by norm_num) hh.ne'
  have hp : 0 < 2 * (Fintype.card (Cell h q) : ℝ) := by rw [cell_card]; positivity
  exact Fintype.card_pos_iff.mp (by exact_mod_cast (show 0 < (Fintype.card (Cell h q) : ℝ)
    by linarith))

end

section
variable {h q : ℕ}

/-- During a step that does not increase the rank, the first vector is
in a fixed subspace and the second belongs to a coset of its perpendicular. -/
theorem count_thin (U : Plane h) (w₀ : Addr h) :
    (∑ p : Cell h q, mark (p.u ∈ U ∧ p.w - w₀ ∈ perp U)) ≤
      (2 : ℝ)^h * 2^q := by
  have ht : (∑ w, mark (w - w₀ ∈ perp U)) = (2:ℝ)^(h - finrank K U) := by
    rw [← dim_perp, ← sum_plane]
    exact Fintype.sum_equiv (Equiv.subRight w₀) _ _ fun _ => rfl
  rw [sum_cells (fun u w (_ : Addr q) => mark (u ∈ U ∧ w - w₀ ∈ perp U))]
  calc
    _ ≤ ∑ u, ∑ w, ∑ _z : Addr q, mark (u ∈ U) * mark (w - w₀ ∈ perp U) := by
      refine sum_le_sum fun u _ => sum_le_sum fun w _ => sum_le_sum fun _ _ => ?_
      rw [← mark_and, ← mark_and]
      exact mark_mono And.right
    _ = _ := by
      simp only [sum_const, card_univ, nsmul_eq_mul, ← mul_sum, ← sum_mul, ht, sum_plane]
      simp only [Addr, Fintype.card_fun, ZMod.card, Fintype.card_fin, Nat.cast_pow, Nat.cast_ofNat]
      rw [← pow_add, Nat.add_sub_of_le (dim_le U), mul_comm]

theorem thin_avg (hh : 0 < h) (U : Plane h) (w₀ : Addr h) :
    (𝔼 p : Cell h q, mark (p.u ∈ U ∧ p.w - w₀ ∈ perp U)) ≤
      4/(2:ℝ)^h := by
  have := cells_nonempty h q hh
  rw [Fintype.expect_eq_sum_div_card]
  refine (div_le_div_of_nonneg_right (count_thin U w₀) (by positivity)).trans ?_
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  have hle : (2:ℝ) ≤ 2^h := by
    simpa using pow_le_pow_right₀ (show (1:ℝ) ≤ 2 by norm_num) hh
  have hc := cell_card h q
  nlinarith [mul_nonneg (show 0 ≤ (2:ℝ)^h * 2^q by positivity) (sub_nonneg.mpr hle)]

end


end Ramsey.Guards
