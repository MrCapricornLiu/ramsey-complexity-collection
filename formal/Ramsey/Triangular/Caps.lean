module
public import Ramsey.Triangular.Classes

/-! # Counting covered pairs on every overlap and every compatible set -/

@[expose] public section
noncomputable section
open scoped Classical BigOperators
open Function Finset Filter
namespace Ramsey.Triangular

open Guards
variable {t n : ℕ}

theorem class_cover (x : Single n t) (J : Site n) :
    pairs J ∩ exposed x ⊆ univ.biUnion fun d => univ.biUnion fun a =>
      pairs (block x d a J) := by
  intro e he
  obtain ⟨he₁,he₂⟩ := mem_inter.mp he
  obtain ⟨d,hd,hd'⟩ := mem_biUnion.mp he₂
  obtain ⟨a,ha,h'⟩ := mem_biUnion.mp hd'
  obtain ⟨hs,hc⟩ := mem_powersetCard.mp he₁
  obtain ⟨hv,_⟩ := mem_powersetCard.mp h'
  exact mem_biUnion.mpr ⟨d,hd,mem_biUnion.mpr ⟨a,ha,mem_powersetCard.mpr
    ⟨fun i hi => mem_filter.mpr ⟨hs hi,(mem_filter.mp (hv hi)).2⟩,hc⟩⟩⟩

theorem class_count {x : Single n t} {y : Paint n} {S : Site n}
    (hd : Disjoint S (remove x y)) (hc : ∃ b, ∀ e ∈ pairs S ∩ exposed x, y e = b)
    (J : Site n) (hj : J ⊆ S) (ht : 0 < limit t) :
    ((pairs J ∩ exposed x).card:ℝ) ≤ (J.card:ℝ)*(16*bits t) := by
  have hh : (pairs J ∩ exposed x).card ≤
      ∑ d, ∑ a, (pairs (block x d a J)).card := by
    apply le_trans (card_le_card (class_cover x J))
    apply le_trans card_biUnion_le
    exact sum_le_sum fun _ _ => card_biUnion_le
  have h₁ (d : Bool) : 2 * (∑ a, (pairs (block x d a J)).card) ≤ J.card*limit t := by
    have h₂ : (∑ a, (block x d a J).card) = J.card := by
      simpa [block] using sum_card_fiberwise_eq_card_filter J univ (fun i => coord (x i) d)
    rw [←h₂, sum_mul, mul_sum]
    apply sum_le_sum
    intro a _
    rw [ColourLoad.pair_card,Nat.choose_two_right]
    apply le_trans (Nat.mul_div_le _ _)
    exact Nat.mul_le_mul_left _ (le_trans (Nat.sub_le _ _) (block_size hd hc J hj d a ht).le)
  have h₃ := h₁ false
  have h₄ := h₁ true
  rw [Fintype.sum_bool] at hh
  rw [←limit_real]
  exact_mod_cast (show (pairs J ∩ exposed x).card ≤ J.card * limit t by omega)

theorem Scale.cap_three {D A : ℝ} (s : Scale t 1 n D A)
    {x : Single n t} {y : Paint n} {S : Site n} (hs : S.card = t)
    (hd : Disjoint S (remove x y)) (hc : ∃ b, ∀ e ∈ pairs S ∩ exposed x, y e = b) :
    ((pairs S ∩ exposed x).card:ℝ) ≤ (t:ℝ)^2 / 4 := by
  have hp : 0 < limit t := by
    have he : (0:ℝ) < limit t := by linarith [limit_real t,s.left]
    exact_mod_cast he
  apply le_trans (class_count hd hc S Subset.rfl hp)
  rw [hs]
  nlinarith [s.hp,s.bits_lt,s.left]

end Ramsey.Triangular
