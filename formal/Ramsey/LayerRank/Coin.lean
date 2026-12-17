module
public import Ramsey.LayerRank.Linear
public import Ramsey.LayerRank.Numbers

/-! # Affine fibres for one new row and column -/

@[expose] public section
noncomputable section
open scoped Classical BigOperators
open Function Finset Filter Module Submodule
open Ramsey.Guards Ramsey.Triangular

namespace Ramsey.LayerRank

variable {I : Type} {h : ℕ} {A Q : Finset I}

/-- All prescribed vectors pair to one with the candidate. -/
def agrees (v : I → Addr h) (A : Finset I) (w : Addr h) : Prop :=
  ∀ i ∈ A, dotProduct (v i) w = 1

theorem affine_count (U : Plane h) (P : Addr h → Prop)
    (hp : ∀ w z, P w → P z → w - z ∈ perp U) :
    (∑ w, mark (P w)) ≤ two ((h:ℝ) - finrank K U) := by
  by_cases he : ∃ z, P z
  · obtain ⟨z,hz⟩ := he
    refine (sum_le_sum fun w _ => mark_mono (fun hw => hp w z hw hz)).trans ?_
    have hs : (∑ w, mark (w-z ∈ perp U)) = ∑ w, mark (w ∈ perp U) :=
      Fintype.sum_equiv (Equiv.subRight z) _ _ fun _ => rfl
    rw [hs, sum_plane, dim_perp, ← two_nat, Nat.cast_sub (dim_le U)]
  · push Not at he
    simp only [mark_not (he _), sum_const_zero]
    exact two_nn _

theorem planes_agree (T : Set (Addr h)) {w z : Addr h}
    (he : ∀ u ∈ T, dotProduct u w = dotProduct u z) :
    w - z ∈ perp (span K T) := by
  apply mem_perp.mpr
  intro v hv
  refine Submodule.span_induction
    (p := fun u _ => dotProduct u (w - z) = 0) ?_ ?_ ?_ ?_ hv
  · intro u hu
    rw [dotProduct_sub, he u hu, sub_self]
  · simp
  · intro u v _ _ hu hv
    rw [add_dotProduct, hu, hv, add_zero]
  · intro a u _ hu
    rw [smul_dotProduct, hu, smul_zero]

theorem agrees_count (v : I → Addr h) (A : Finset I) :
    (∑ w, mark (agrees v A w)) ≤ two ((h:ℝ) - rk v A) := by
  apply affine_count (space v A)
  intro w z hw hz
  apply planes_agree
  rintro _ ⟨i,hi,rfl⟩
  exact (hw i hi).trans (hz i hi).symm

theorem growth_count (v : I → Addr h) (A : Finset I) {u : Addr h}
    (hu : u ∉ space v A) :
    (∑ w, mark (dotProduct u w = 1 ∧ agrees v A w)) ≤
      two ((h:ℝ) - rk v A - 1) := by
  let T := insert u (v '' (A : Set I))
  have hl : space v A < span K T := by
    refine lt_of_le_not_ge (span_mono (Set.subset_insert _ _)) ?_
    exact fun h => hu (h (subset_span (Set.mem_insert _ _)))
  have hd : rk v A + 1 ≤ finrank K (span K T) :=
    Submodule.finrank_lt_finrank_of_lt hl
  have hd' : (rk v A : ℝ) + 1 ≤ finrank K (span K T) := by exact_mod_cast hd
  refine le_trans (affine_count (span K T) _ ?_) (two_mono (by linarith))
  intro w z hw hz
  apply planes_agree
  rintro _ (rfl | ⟨i,hi,rfl⟩)
  · exact hw.1.trans hz.1.symm
  · exact (hw.2 i hi).trans (hz.2 i hi).symm

theorem old_count (v : I → Addr h) (A : Finset I) (u : Addr h) :
    (∑ w, mark (dotProduct u w = 1 ∧ agrees v A w)) ≤ two ((h:ℝ) - rk v A) :=
  (sum_le_sum (fun _ _ => mark_mono And.right)).trans (agrees_count _ _)

/-- This bound allows the permitted columns to depend on the new row.
The diagonal equation is retained when those columns are counted. -/
theorem cell_estimate (hh : 0 < h) {P : Cell h 0 → Prop}
    (R : Addr h → Prop) (V : Addr h → Prop)
    (hp : ∀ p, P p → R p.u ∧ V p.w) {a b e : ℝ}
    (hr : (∑ u, mark (R u)) ≤ two a)
    (hv : ∀ u, R u → (∑ w, mark (dotProduct u w = 1 ∧ V w)) ≤ two b)
    (he : a + b ≤ 2*(h:ℝ) - 1 + e) :
    (𝔼 p, mark (P p)) ≤ adjust h * two e := by
  apply avg_count hh
  refine (sum_le_sum fun p _ => mark_mono (hp p)).trans ?_
  rw [sum_cells (fun u w (_ : Addr 0) => mark (R u ∧ V w))]
  have hs (u w : Addr h) : (∑ _z : Addr 0,
      mark (dotProduct u w = 1) * mark (R u ∧ V w)) =
      mark (R u) * mark (dotProduct u w = 1 ∧ V w) := by
    have h₀ : Fintype.card (Addr 0) = 1 := by simp [Addr]
    rw [sum_const, card_univ, h₀, one_smul, mark_and, mark_and, mul_left_comm]
  simp_rw [hs, ← mul_sum]
  have hrow (u : Addr h) : mark (R u) * (∑ w, mark (dotProduct u w = 1 ∧ V w)) ≤
      mark (R u) * two b := by
    by_cases hu : R u
    · exact mul_le_mul_of_nonneg_left (hv u hu) (mark_nonneg _)
    · rw [mark_not hu, zero_mul, zero_mul]
  refine (sum_le_sum fun u _ => hrow u).trans ?_
  rw [← sum_mul]
  refine (mul_le_mul_of_nonneg_right hr (two_nn _)).trans ?_
  rw [← two_add]
  exact two_mono he

def fits (u w : I → Addr h) (E Q : Finset I) (p : Cell h 0) : Prop :=
  agrees u E p.w ∧ agrees w Q p.u

theorem cell_growth (hh : 0 < h) (u w : I → Addr h) (E Q M : Finset I)
    (hEM : E ⊆ M) {q : ℕ} (hq : q ≤ rk u E + rk w Q) :
    (𝔼 p : Cell h 0, mark (fits u w E Q p ∧ p.u ∉ space u M)) ≤ adjust h * two (-q) := by
  refine cell_estimate hh (fun v => agrees w Q v ∧ v ∉ space u M) (agrees u E)
    (fun p hp => ⟨⟨hp.1.2,hp.2⟩, hp.1.1⟩)
    ((sum_le_sum (fun _ _ => mark_mono And.left)).trans (agrees_count w Q))
    (fun v hv => growth_count u E (fun he => hv.2 (space_mono _ hEM he))) ?_
  have ht : (q:ℝ) ≤ (rk u E : ℝ) + rk w Q := by exact_mod_cast hq
  linarith

theorem cell_stall (hh : 0 < h) (u w : I → Addr h) (E Q M : Finset I)
    {k : ℕ} (hk : rk u M ≤ rk u E + k) :
    (𝔼 p : Cell h 0, mark (fits u w E Q p ∧ p.u ∈ space u M)) ≤
      adjust h * two ((k:ℝ) + 1 - h) := by
  have hr : (∑ v, mark (v ∈ space u M)) ≤ two (rk u M) := by
    rw [two_nat, sum_plane]
    exact le_rfl
  refine cell_estimate hh (fun v => v ∈ space u M) (agrees u E)
    (fun p hp => ⟨hp.2,hp.1.1⟩) hr (fun v _ => old_count u E v) ?_
  have ht : (rk u M:ℝ) ≤ (rk u E : ℝ) + k := by exact_mod_cast hk
  linarith

theorem cell_loose (hh : 0 < h) (u w : I → Addr h) (E Q : Finset I) :
    (𝔼 p : Cell h 0, mark (fits u w E Q p)) ≤ two (2 - rk u E - rk w Q) := by
  refine le_trans (cell_estimate hh (agrees w Q) (agrees u E) (fun p hp => ⟨hp.2,hp.1⟩)
    (agrees_count w Q) (fun v _ => old_count u E v)
    (e := 1 - rk u E - rk w Q) (by linarith)) ?_
  refine (mul_le_mul_of_nonneg_right (adjust_le hh) (two_nn _)).trans ?_
  conv_lhs => rw [← two_one, ← two_add]
  exact two_mono (by linarith)

end Ramsey.LayerRank
