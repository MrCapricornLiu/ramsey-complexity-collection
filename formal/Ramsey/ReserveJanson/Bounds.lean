module
public import Ramsey.ReserveJanson.Seeds
public import Ramsey.ReserveJanson.Shared

/-! # The three ranges of projection size -/

@[expose] public section
noncomputable section
open Finset
open scoped Classical BigOperators
namespace Ramsey.ReserveJanson

variable {I X V J : Type} [Fintype X] {L : ℕ}
    {F : Finset (I × I)} {v : X → I → V} {K : I → Finset J}
    {code : I → V → Seed J L} {G : Finset (Seed J L)} {w : Seed J L → X → ℝ}
    {Q : I → ℝ} {s : ℕ} {P r T : ℝ}

theorem projection_nonneg {f : X → ℝ} (hf : Distribution f)
    (v : X → I → V) (U : Finset I) (x : X) : 0 ≤ projection v f U x := by
  refine sum_nonneg fun y _ => mul_nonneg (hf.1 y) ?_
  unfold flag
  split <;> norm_num

theorem Caps.positive (h : Caps F v K G w Q s P r T) (i : I) : 0 < Q i := by
  by_contra! hi
  exact h.full.not_ge ((h.combined i).trans (mul_nonpos_of_nonneg_of_nonpos (by positivity) hi))

variable [LinearOrder I]

/-- On a small set the two factors, one for the per-seed probability and
one for the shared bits, cost at most s bits per position. -/
theorem Caps.middle (h : Caps F v K G w Q s P r T) (ho : ∀ p ∈ F, p.1 < p.2)
    {z : Seed J L} (hz : z ∈ G) {U : Finset I} (hu : U.card ≤ s) (x : X) :
    projection v (w z) U x * 2 ^ edges F U ≤ 3 * r ^ U.card := by
  have hexp : U.card.choose 2 + edges F U ≤ s * U.card := by
    calc
      _ ≤ U.card.choose 2 + U.card.choose 2 := Nat.add_le_add_left (edges_le ho U) _
      _ ≤ U.card * (U.card - 1) := by rw [Nat.choose_two_right]; omega
      _ ≤ _ := by
        rw [Nat.mul_comm s]
        exact Nat.mul_le_mul_left _ ((Nat.sub_le _ _).trans hu)
  have hc : (2 : ℝ) ^ U.card.choose 2 * 2 ^ edges F U ≤ r ^ U.card * ∏ i ∈ U, Q i := by
    calc
      _ = (2 : ℝ) ^ (U.card.choose 2 + edges F U) := (pow_add _ _ _).symm
      _ ≤ (2 : ℝ) ^ (s * U.card) := pow_le_pow_right₀ (by norm_num) hexp
      _ = ∏ _i ∈ U, (2 : ℝ) ^ s := by rw [prod_const, pow_mul]
      _ ≤ ∏ i ∈ U, r * Q i := prod_le_prod₀ (fun _ _ => by positivity) (fun i _ => h.localSize i)
      _ = _ := by rw [prod_mul_distrib, prod_const]
  apply (mul_le_mul_iff_left₀ (prod_pos (s := U) (fun i _ => h.positive i))).mp
  rw [mul_right_comm, mul_assoc (3 : ℝ)]
  calc
    _ ≤ 3 * 2 ^ U.card.choose 2 * 2 ^ edges F U :=
      mul_le_mul_of_nonneg_right (h.small z hz U hu x) (by positivity)
    _ ≤ _ := by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hc (by norm_num)

variable [Fintype J] [DecidableEq J]

/-- The endpoint estimate (23) before multiplication by the single shared bit. -/
theorem Caps.endpoints (h : Caps F v K G w Q s P r T) (hd : Seeded F v K code G w)
    (ho : ∀ p ∈ F, p.1 < p.2) {p : I × I} (hp : p ∈ F) (x : X) :
    projection v (mix G w) {p.1,p.2} x * P ^ 2 ≤ 12 := by
  let U : Finset I := {p.1,p.2}
  let Z := Q p.1 * Q p.2
  let a := (K p.1).card + (K p.2).card
  have hZ : 0 < Z := mul_pos (h.positive _) (h.positive _)
  have hn := (ho p hp).ne
  have hU : U.card = 2 := card_pair hn
  have hf (z : Seed J L) (hz : z ∈ G) : projection v (w z) U x ≤ 6 / Z := by
    apply (le_div_iff₀ hZ).mpr
    have hs := h.small z hz U (hU.le.trans h.cut) x
    rw [hU, Nat.choose_self, pow_one] at hs
    unfold U at hs
    rw [prod_pair hn] at hs
    exact hs.trans (by norm_num)
  have hm : (L : ℝ) ^ a * projection v (mix G w) U x ≤ 2 * (6 / Z) :=
    (pair _ _ _ _ L F v K code G w hd).2 p hp x _ (by positivity) hf
  have hc : P ^ 2 ≤ (L : ℝ) ^ a * Z := by
    calc
      _ = P * P := sq _
      _ ≤ ((L : ℝ) ^ (K p.1).card * Q p.1) * ((L : ℝ) ^ (K p.2).card * Q p.2) :=
        mul_le_mul (h.combined _) (h.combined _) h.full.le (h.full.le.trans (h.combined _))
      _ = _ := by unfold Z a; rw [pow_add]; ring
  calc
    _ ≤ projection v (mix G w) U x * ((L : ℝ) ^ a * Z) :=
      mul_le_mul_of_nonneg_left hc (projection_nonneg hd.mixed _ _ _)
    _ = ((L : ℝ) ^ a * projection v (mix G w) U x) * Z := by ring
    _ ≤ 2 * (6 / Z) * Z := mul_le_mul_of_nonneg_right hm hZ.le
    _ = 12 := by field_simp; ring

theorem Caps.bound (h : Caps F v K G w Q s P r T) (hd : Seeded F v K code G w)
    (ho : ∀ p ∈ F, p.1 < p.2) {U : Finset I} (he : 0 < edges F U) (x : X) :
    projection v (mix G w) U x * 2 ^ edges F U ≤ cap s P r T U.card := by
  have h₂ : ¬ U.card < 2 := by
    intro hu
    exact (he.trans_le (edges_le ho U)).ne' (Nat.choose_eq_zero_of_lt hu)
  rw [cap, ite_eq_right h₂]
  by_cases hu : U.card = 2
  · rw [ite_eq_left hu]
    have heq : edges F U = 1 := by
      have he' := edges_le ho U
      rw [hu, Nat.choose_self] at he'
      omega
    rw [heq, pow_one, le_div_iff₀ (pow_pos h.full 2), mul_right_comm]
    obtain ⟨p,hp,_,rfl⟩ := edges_pair ho hu he
    linarith only [h.endpoints hd ho hp x]
  rw [ite_eq_right hu, mix_projection, expect_mul]
  refine expect_le (good_nonempty hd.alphabet hd.many) fun z hz => ?_
  split
  · exact h.middle ho hz ‹U.card ≤ s› x
  exact h.large z hz U (lt_of_not_ge ‹¬ U.card ≤ s›) x

end Ramsey.ReserveJanson
