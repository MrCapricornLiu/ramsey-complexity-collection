module
public import Ramsey.Signed.Toggle
public import Ramsey.Signed.Scale

/-! # A uniform bound for small families of signed averages -/

@[expose] public section
noncomputable section
open Finset Filter Function
open scoped Classical BigOperators
open Ramsey.Guards (mark mark_of mark_not mark_nonneg mark_and mark_mono mark_union
  mark_all mark_sum avg_product avg_update)
namespace Ramsey.Signed

section
variable {r n κ : ℕ}

theorem toggle_numeric (s : Scale r n κ) :
    4*((κ^2 : ℕ):ℝ) / (n:ℝ) ≤ tiny κ 512 ^ 2 * tiny κ 1024 := by
  rw [tiny_pow, tiny_mul, ← mul_one_div, Nat.cast_pow]
  have h₄ : 4*(κ:ℝ)^2 ≤ (κ:ℝ)^3 := by
    rw [show (κ:ℝ)^3 = κ * (κ:ℝ)^2 by ring]
    exact mul_le_mul_of_nonneg_right (le_trans (by norm_num) s.k64) (by positivity)
  refine (mul_le_mul_of_nonneg_left (one_div_le_one_div_of_le
    (pow_pos s.k0 4096) s.nlo) (by positivity)).trans ?_
  exact s.spend h₄ (by decide)

theorem toggle_tail {Ω : Type} [Fintype Ω] [Nonempty Ω] [NeZero n]
    (s : Scale r n κ) {f : Ω → Fin n → ℝ} (hf : Toggles f) :
    (𝔼 ω, mark (tiny κ 512 < |𝔼 i, f ω i|)) ≤ tiny κ (1024*(κ^2)) := by
  have hh := avg_moment hf (κ^2)
  rw [Fintype.card_fin] at hh
  apply le_of_mul_le_mul_right _
    (show 0 < tiny κ 512 ^ (2*(κ^2)) from pow_pos (s.tiny_pos _) _)
  refine ((even_markov (fun ω => 𝔼 i, f ω i) (κ^2) _ (s.tiny_pos _).le).trans hh).trans ?_
  rw [pow_mul, ← tiny_pow κ 1024, mul_comm (tiny κ 1024 ^ (κ^2)), ← mul_pow]
  exact pow_le_pow_left₀ (by positivity) (toggle_numeric s) _

theorem union_toggles {I : Type} [Fintype I] [NeZero n] (s : Scale r n κ)
    (f : I → Bits r n → Fin n → ℝ) (H : I → Prop) (ht : ∀ i, H i → Toggles (f i))
    (hc : (Fintype.card I : ℝ) ≤ (κ : ℝ)^(40000*r)) :
    (𝔼 ω, mark (¬∀ i, H i → |𝔼 x, f i ω x| ≤ tiny κ 512)) ≤ tiny κ 16 := by
  let P (i : I) (ω : Bits r n) := H i ∧ tiny κ 512 < |𝔼 x, f i ω x|
  have hp (i : I) : (𝔼 ω, mark (P i ω)) ≤ tiny κ (1024*(κ^2)) := by
    by_cases hi : H i
    · simpa [P,hi] using toggle_tail s (ht i hi)
    · simpa [P,hi] using (s.tiny_pos (1024*(κ^2))).le
  refine (mark_union _ P ?_ hp).trans (s.spend hc ?_)
  · intro ω h
    push Not at h
    exact h
  · have hr := s.r_le
    have hl := s.large
    nlinarith

end

section
variable {J L : Type} [DecidableEq L] [DecidableEq J]

omit [DecidableEq J] in
theorem spin_away (S : Finset J) (k : J → L) (a : L) (ω : L → Bool)
    (ha : ∀ j ∈ S, k j ≠ a) :
    (∏ j ∈ S, spin (bitFlip a ω (k j))) = ∏ j ∈ S, spin (ω (k j)) :=
  prod_congr rfl fun j hj => by rw [flip_ne _ _ (ha j hj)]

theorem spin_once (S : Finset J) (k : J → L) (a : L) (ω : L → Bool)
    {i : J} (hi : i ∈ S) (he : k i = a) (ha : ∀ j ∈ S, j ≠ i → k j ≠ a) :
    (∏ j ∈ S, spin (bitFlip a ω (k j))) = -(∏ j ∈ S, spin (ω (k j))) := by
  rw [← mul_prod_erase _ _ hi, ← mul_prod_erase S (fun j => spin (ω (k j))) hi,
    he, flip_same, spin_flip, neg_mul]
  exact congrArg (fun y => -(spin (ω a)*y))
    (spin_away _ _ _ _ (fun j hj => ha j (mem_erase.mp hj).2 (mem_erase.mp hj).1))

end


end Ramsey.Signed
