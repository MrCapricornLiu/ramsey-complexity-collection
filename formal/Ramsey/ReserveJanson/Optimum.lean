module
public import Ramsey.ReserveJanson.FirstPositions
public import Ramsey.ReserveJanson.Selectors

/-! # The same optimal number of clauses for every relabelling -/

@[expose] public section
noncomputable section
open Finset Function BinaryRamsey
open scoped Classical BigOperators
namespace Ramsey.ReserveJanson

variable {m u : ℕ} {ε : ℝ}

theorem ratio_lower (hm : 0 < m) (he : 0 < ε) :
    (4/9 - ε) * ((3*m).choose 2 : ℝ) ≤ 2 * (1 - ε) * (m : ℝ)^2 := by
  rw [Nat.cast_choose_two]
  push_cast
  have hm' : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have h : 0 ≤ ε * (m : ℝ) * (m - 1) := by positivity
  have h' : 0 ≤ ε * (m : ℝ)^2 := by positivity
  linarith only [h, h', hm']

theorem ratio_upper (m : ℕ) :
    ((2*m).choose 2 : ℝ) ≤ 4/9 * ((3*m).choose 2 : ℝ) := by
  rw [Nat.cast_choose_two, Nat.cast_choose_two]
  push_cast
  linarith only [show (0 : ℝ) ≤ m by positivity]

theorem ratio (hm : 0 < m) (he : 0 < ε)
    (hl : 2 * (1 - ε) * (m : ℝ)^2 * ((2 : ℝ)^m)^2 < (u : ℝ))
    (hu : u ≤ (2*m).choose 2 * (2^m)^2) :
    |(u : ℝ) / Fintype.card (ClauseIndex m) - 4/9| ≤ ε := by
  rw [clause_index_card]
  push_cast
  have hp : (0 : ℝ) < ((3*m).choose 2 : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos (by omega))
  have hn : 0 < ((3*m).choose 2 : ℝ) * ((2:ℝ)^m)^2 := by positivity
  rw [abs_le]
  constructor
  · rw [le_sub_iff_add_le, neg_add_eq_sub, le_div_iff₀ hn, ← mul_assoc]
    exact (mul_le_mul_of_nonneg_right (ratio_lower hm he) (by positivity)).trans hl.le
  · apply le_trans _ he.le
    rw [sub_nonpos, div_le_iff₀ hn, ← mul_assoc]
    exact le_trans (by exact_mod_cast hu)
      (mul_le_mul_of_nonneg_right (ratio_upper m) (by positivity))

theorem optimum : OptimumGoal := by
  intro m g ε hm he hthin hbad
  let S := Core.coreSizes (Core.signed g)
  let u := sInf S
  have hS : S.Nonempty := ⟨_, index_upper hbad⟩
  have h : IsLeast S u := ⟨Nat.sInf_mem hS, fun _ hn => Nat.sInf_le hn⟩
  have hu := h.2 (index_upper hbad)
  refine ⟨u, ratio hm he (index_lower hthin h.1) hu, hu, ?_⟩
  intro σ
  have all (h' : RG m) (hs : simple h' = reindex σ (simple g)) :
      IsLeast (Core.coreSizes (Core.signed h')) u := by rw [relabel hs]; exact h
  obtain ⟨z,hz⟩ := representative (reindex σ (simple g))
  exact ⟨hz ▸ core_unsat (all z hz).1, hz ▸ Core.minimum_equiv z (all z hz), all⟩

end Ramsey.ReserveJanson
